from dataclasses import dataclass
from typing import List
from functools import reduce
import operator

@dataclass
class Prop:
    def __repr__(self):
        return self.__str__()

@dataclass(repr=False)
class PVar(Prop):
    var: str
    def __str__(self):
        return self.var

@dataclass(repr=False)
class PTrue(Prop):
    def __str__(self):
        return "True"

@dataclass(repr=False)
class PFalse(Prop):
    def __str__(self):
        return "False"

@dataclass(repr=False)
class PAnd(Prop):
    clauses: List[Prop]
    def __str__(self):
        return "(" + " /\\ ".join(map(str, self.clauses)) + ")"

@dataclass(repr=False)
class POr(Prop):
    clauses: List[Prop]
    def __str__(self):
        return "(" + " \\/ ".join(map(str, self.clauses)) + ")"

@dataclass(repr=False)
class PNot(Prop):
    p: Prop
    def __str__(self):
        return f"~{self.p}"

# ================== Flatten CNF ==================
def flatten(prop: Prop) -> List[List[Prop]]:
    if isinstance(prop, PAnd):
        result = []
        for c in prop.clauses:
            result.extend(flatten(c))
        return result
    elif isinstance(prop, POr):
        disj = []
        for c in prop.clauses:
            if isinstance(c, POr):
                disj.extend(c.clauses)
            else:
                disj.append(c)
        return [disj]
    else:
        return [[prop]]

# ================== DPLL solver ==================
def dpll(cnf_prop: Prop) -> dict:
    cnf_flat = flatten(cnf_prop)
    # 映射变量到索引
    name_map = {}
    var_idx = 1
    numbered = []
    for clause in cnf_flat:
        cnums = []
        for lit in clause:
            name = str(lit).strip("~")
            if name not in name_map:
                name_map[name] = var_idx
                var_idx += 1
            idx = name_map[name]
            if "~" in str(lit):
                cnums.append(-idx)
            else:
                cnums.append(idx)
        numbered.append(cnums)

    def unit_propagate(clauses, model):
        while True:
            unit_clauses = [c for c in clauses if len(c) == 1]
            if not unit_clauses:
                break
            lit = unit_clauses[0][0]
            val = lit > 0
            var = abs(lit)
            if var in model and model[var] != val:
                return None
            model[var] = val
            new_clauses = []
            for clause in clauses:
                if lit in clause:
                    continue
                if -lit in clause:
                    new_clause = [x for x in clause if x != -lit]
                    if not new_clause:
                        return None
                    new_clauses.append(new_clause)
                else:
                    new_clauses.append(clause)
            clauses = new_clauses
        return clauses, model

    def dpll_rec(clauses, model):
        res = unit_propagate([c[:] for c in clauses], model.copy())
        if res is None:
            return None
        clauses, model = res
        if not clauses:
            return model
        for c in clauses:
            if not c:
                return None
        vars_left = set(abs(lit) for clause in clauses for lit in clause) - set(model.keys())
        if not vars_left:
            return model
        var = next(iter(vars_left))
        for val in [True, False]:
            new_model = model.copy()
            new_model[var] = val
            new_clauses = []
            for clause in clauses:
                if (var if val else -var) in clause:
                    continue
                if (-var if val else var) in clause:
                    new_clause = [x for x in clause if x != (-var if val else var)]
                    if not new_clause:
                        break
                    new_clauses.append(new_clause)
                else:
                    new_clauses.append(clause[:])
            else:
                result = dpll_rec(new_clauses, new_model)
                if result is not None:
                    return result
        return None

    model = dpll_rec(numbered, {})
    if model is None:
        return "unsat"
    inv_map = {v: k for k, v in name_map.items()}
    result = {inv_map[k]: v for k, v in model.items()}
    for name in inv_map.values():
        if name not in result:
            result[name] = False
    return result

# ================== Main ==================
if __name__ == '__main__':
    N = 100000
    # 用迭代构建 PAnd，避免递归
    vars_list = [PVar(f"b_{i}") for i in range(N)]
    prop = PAnd(vars_list)

    res = dpll(prop)
    print(res)
