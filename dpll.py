import unittest
from typing import List
from dataclasses import dataclass

from z3 import *

# In this problem, you will implement the DPLL algorithm as discussed
# in the class.

########################################
# This bunch of src declare the syntax for the propositional logic, we
# repeat here:
'''
P ::= p
    | T
    | F
    | P /\ P
    | P \/ P
    | P -> P
    | ~P
'''

@dataclass
class Prop:
    def __repr__(self):
        return self.__str__()
        


@dataclass(repr=False)
class PVar(Prop):
    var: str

    def __str__(self):
        return self.var
    
    def __repr__(self):
        return self.__str__()

    def __hash__(self):
        return hash(self.var)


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
    left: Prop
    right: Prop

    def __str__(self):
        return f"({self.left} /\\ {self.right})"


@dataclass(repr=False)
class POr(Prop):
    left: Prop
    right: Prop

    def __str__(self):
        return f"({self.left} \\/ {self.right})"


@dataclass(repr=False)
class PImplies(Prop):
    left: Prop
    right: Prop

    def __str__(self):
        return f"({self.left} -> {self.right})"


@dataclass(repr=False)
class PNot(Prop):
    p: Prop

    def __str__(self):
        return f"~{self.p}"


# Exercise 3-1: try to complete the `to_z3()` method to make
# we can convert the above defined syntax into Z3's representation, so
# that we can check it's validity easily:
def to_z3(prop: Prop) -> z3.BoolRef:
    match prop:
        case PVar(var):
            return Bool(var)
        case PTrue():
            return True
        case PFalse():
            return False
        case PAnd(left, right):
            return And(to_z3(left), to_z3(right))
        case POr(left, right):
            return Or(to_z3(left), to_z3(right))
        case PImplies(left, right):
            return Implies(to_z3(left), to_z3(right))
        case PNot(p):
            return Not(to_z3(p))



#####################
# Exercise 3-2: try to implement the `ie()` method to do the 
# implication elimination, as we've discussed in the class.
# recall the conversion rules:
#   C(p)      = p
#   C(~P)     = ~C(P)
#   C(P/\Q)   = C(P) /\ C(Q)
#   C(P\/Q)   = C(P) \/ C(Q)
#   C(P->Q)   = ~C(P) \/ C(Q)

def ie(prop: Prop) -> Prop:
    match prop:
        case PVar() | PTrue() | PFalse():
            return prop
        case PNot(p):
            return PNot(ie(p))
        case PAnd(left, right):
            return PAnd(ie(left), ie(right))
        case POr(left, right):
            return POr(ie(left), ie(right))
        case PImplies(left, right):
            # P -> Q 变成 ~P \/ Q
            return POr(PNot(ie(left)), ie(right))


# Exercise 3-3: try to implement the `nnf()` method to convert the
# proposition to nnf, as we've discussed in the class.
# recall the conversion rules:
#   C(p)       = p
#   C(~p)      = ~p
#   C(~~P)     = C(P)
#   C(P/\Q)    = C(P) /\ C(Q)
#   C(P\/Q)    = C(P) \/ C(Q)
#   C(~(P/\Q)) = C(~P) \/ C(~Q)
#   C(~(P\/Q)) = C(~P) /\ C(~Q)
def nnf(prop_without_implies: Prop) -> Prop:
    match prop_without_implies:
        case PImplies(_, _):
            raise Exception("Proposition should not contain implication in NNF conversion")
        # 基本情况
        case PVar() | PTrue() | PFalse():
            return prop_without_implies
        # 双重否定
        case PNot(PNot(p)):
            return nnf(p)
        # 德摩根律
        case PNot(PAnd(left, right)):
            return POr(nnf(PNot(left)), nnf(PNot(right)))
        case PNot(POr(left, right)):
            return PAnd(nnf(PNot(left)), nnf(PNot(right)))
        # 普通否定（~p）
        case PNot(p):
            if isinstance(p, (PVar, PTrue, PFalse)):
                return PNot(p)
            else:
                # ⚠️ 如果不是原子，但上面几种情况都没匹配，说明是复杂式子
                # 理论上不会进到这里
                raise Exception(f"Unexpected negation structure: {p}")
        # 合取 / 析取
        case PAnd(left, right):
            return PAnd(nnf(left), nnf(right))
        case POr(left, right):
            return POr(nnf(left), nnf(right))
        case _:
            raise Exception(f"Unexpected case: {prop_without_implies}")

# Exercise 3-4: try to implement the `cnf()` method to convert the
# proposition to cnf, as we've discussed in the class.
# recall the conversion rules:
#   C(p)    = p
#   C(~p)   = ~p
#   C(P/\Q) = C(P) /\ C(Q)
#   C(P\/Q) = D(C(P), C(Q))
#
#   D(P=P1/\P2, Q) = D(P1, Q) /\ D(P2, Q)
#   D(P, Q=Q1/\Q2) = D(P, Q1) /\ D(P, Q2)
#   D(P, Q)        = P \/ Q
def cnf(nnf_prop: Prop) -> Prop:
    def cnf_d(left: Prop, right: Prop) -> Prop:
        match left:
            case PAnd(p1, p2):
                return PAnd(cnf_d(p1, right), cnf_d(p2, right))
        match right:
            case PAnd(q1, q2):
                return PAnd(cnf_d(left, q1), cnf_d(left, q2))
        return POr(left, right)
            
    match nnf_prop:
        case PAnd(left, right):
            return PAnd(cnf(left), cnf(right))
        case POr(left, right):
            return cnf_d(cnf(left), cnf(right))
        case _:
            return nnf_prop

def flatten(cnf_prop: Prop) -> List[List[Prop]]:
    """Flatten CNF Propositions to nested list structure .

    The CNF Propositions generated by `cnf` method is AST.
    This method can flatten the AST to a nested list of Props.
    For example: "((~p1 \\/ ~p3) /\\ (~p1 \\/ p4))" can be
    transfer to "[[~p1, ~p3], [~p1, p4]]".

    Parameters
    ----------
    cnf_prop : Prop
        CNF Propositions generated by `cnf` method.

    Returns
    -------
    List[List[Prop]
        A nested list of Props, first level lists are connected by `And`,
        and second level lists is connected by `Or`.

    """
    
    def get_atom_from_disjunction(prop: Prop) -> List[Prop]:
        match prop:
            case POr(left, right):
                return get_atom_from_disjunction(left) + get_atom_from_disjunction(right)
            case _:
                return [prop]
    
    match cnf_prop:
        case PAnd(left, right):
            return flatten(left) + flatten(right)
        case POr():
            return [get_atom_from_disjunction(cnf_prop)]
        case _ :
            return [[cnf_prop]]


def dpll(prop: Prop) -> dict:
    cnf_flat = flatten(cnf(nnf(ie(prop))))
    print(cnf_flat)

    def get_vars(clauses):
        return {abs(lit) for clause in clauses for lit in clause}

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
        vars_left = get_vars(clauses) - set(model.keys())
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

    numbered = []
    name_map = {}
    var_idx = 1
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

    model = dpll_rec(numbered, {})
    if model is None:
        return "unsat"
    inv_map = {v: k for k, v in name_map.items()}
    result = {inv_map[k]: v for k, v in model.items()}
    for name in inv_map.values():
        if name not in result:
            result[name] = False
    return result


def dpll_concurrent(prop: Prop) -> dict:
    cnf_flat = flatten(cnf(nnf(ie(prop))))
    print(cnf_flat)

    import threading

    # build name map and numbered CNF (ints) as previous solution did
    numbered = []
    name_map = {}
    var_idx = 1
    for clause in cnf_flat:
        cnums = []
        for lit in clause:
            s = str(lit)
            name = s.strip("~")
            if name not in name_map:
                name_map[name] = var_idx
                var_idx += 1
            idx = name_map[name]
            if "~" in s:
                cnums.append(-idx)
            else:
                cnums.append(idx)
        numbered.append(cnums)

    # helper: unit propagation and pure literal elimination
    def unit_propagate(clauses, model):
        while True:
            # conflict?
            for c in clauses:
                if len(c) == 0:
                    return None
            # find unit
            unit = None
            for c in clauses:
                if len(c) == 1:
                    unit = c[0]
                    break
            if unit is None:
                break
            val = unit > 0
            var = abs(unit)
            if var in model and model[var] != val:
                return None
            model[var] = val
            new_clauses = []
            for clause in clauses:
                if unit in clause:
                    continue
                if -unit in clause:
                    new_c = [x for x in clause if x != -unit]
                    if len(new_c) == 0:
                        return None
                    new_clauses.append(new_c)
                else:
                    new_clauses.append(clause[:])
            clauses = new_clauses
        # pure literal elimination (simple pass)
        all_lits = {lit for cl in clauses for lit in cl}
        vars_set = {abs(l) for l in all_lits}
        for v in list(vars_set):
            pos = (v in all_lits)
            neg = (-v in all_lits)
            if pos != neg:
                val = pos
                model[v] = val
                new_clauses = [c for c in clauses if (v if val else -v) not in c]
                clauses = new_clauses
                # after eliminating, restart unit propagation loop
                return unit_propagate(clauses, model)
        return clauses, model

    # recursive DPLL that checks stop_event periodically
    def dpll_rec(clauses, model, stop_event):
        if stop_event.is_set():
            return None
        res = unit_propagate([c[:] for c in clauses], model.copy())
        if res is None:
            return None
        clauses, model = res
        if not clauses:
            return model
        for c in clauses:
            if len(c) == 0:
                return None
        # choose variable to branch
        vars_left = {abs(l) for cl in clauses for l in cl} - set(model.keys())
        if not vars_left:
            return model
        var = next(iter(vars_left))

        # branching: try True then False (but in concurrent mode we'll parallelize)
        # prepare simplified clauses for both branches
        def simplify_for(clauses, var, val):
            new_clauses = []
            lit_true = var if val else -var
            lit_false = -var if val else var
            for clause in clauses:
                if lit_true in clause:
                    continue
                if lit_false in clause:
                    new_clause = [x for x in clause if x != lit_false]
                    if len(new_clause) == 0:
                        # conflict marker: return None to indicate immediate conflict
                        return None
                    new_clauses.append(new_clause)
                else:
                    new_clauses.append(clause[:])
            return new_clauses

        # We'll run the two branches in separate threads and take the first success.
        result_container = {"res": None}
        stop_event_local = threading.Event()

        def worker(val):
            if stop_event_local.is_set():
                return
            new_model = model.copy()
            new_model[var] = val
            simplified = simplify_for(clauses, var, val)
            if simplified is None:
                return
            r = dpll_rec(simplified, new_model, stop_event_local)
            if r is not None:
                # first writer wins
                if not stop_event_local.is_set():
                    result_container["res"] = r
                    stop_event_local.set()

        t1 = threading.Thread(target=worker, args=(True,))
        t2 = threading.Thread(target=worker, args=(False,))
        t1.start()
        t2.start()
        # wait for either to finish with result or both to finish
        while t1.is_alive() or t2.is_alive():
            if stop_event_local.is_set():
                break
            # small sleep to yield
            import time
            time.sleep(0.001)
        # ensure threads finished
        stop_event_local.set()
        t1.join()
        t2.join()
        return result_container["res"]

    model_nums = dpll_rec(numbered, {}, threading.Event())
    if model_nums is None:
        return "unsat"
    # map back to names
    inv_map = {v: k for k, v in name_map.items()}
    result = {inv_map[k]: v for k, v in model_nums.items()}
    # ensure all names present
    for name in name_map.keys():
        if name not in result:
            result[name] = False
    return result


#####################
# test cases:

# p -> (q -> ~p)
test_prop_1 = PImplies(PVar('p'), PImplies(PVar('q'), PVar('p')))

# ~((p1 \/ ~p2) /\ (p3 \/ ~p4))
test_prop_2 = PNot(PAnd(
    POr(PVar("p1"), PNot(PVar("p2"))),
    POr(PVar("p3"), PNot(PVar("p4")))
))


# #####################
class TestDpll(unittest.TestCase):
    def test_to_z3_1(self):
        self.assertEqual(str(to_z3(test_prop_1)), "Implies(p, Implies(q, p))")

    def test_to_z3_2(self):
        self.assertEqual(str(to_z3(test_prop_2)), "Not(And(Or(p1, Not(p2)), Or(p3, Not(p4))))")

    def test_ie_1(self):
        self.assertEqual(str(ie(test_prop_1)), "(~p \\/ (~q \\/ p))")
    
    def test_ie_2(self):
        self.assertEqual(str(ie(test_prop_2)), "~((p1 \\/ ~p2) /\\ (p3 \\/ ~p4))")
    
    def test_nnf_1(self):
        self.assertEqual(str(nnf(ie(test_prop_1))), "(~p \\/ (~q \\/ p))")

    def test_nnf_2(self):
        self.assertEqual(str(nnf(ie(test_prop_2))), "((~p1 /\\ p2) \\/ (~p3 /\\ p4))")

    def test_cnf_1(self):
        self.assertEqual(str(cnf(nnf(ie(test_prop_1)))), "(~p \\/ (~q \\/ p))")

    def test_cnf_2(self):
        self.assertEqual(str(cnf(nnf(ie(test_prop_2)))),
                         "(((~p1 \\/ ~p3) /\\ (~p1 \\/ p4)) /\\ ((p2 \\/ ~p3) /\\ (p2 \\/ p4)))")

    def test_cnf_flatten_1(self):
        test_1_flatten = flatten(cnf(nnf(ie(test_prop_1))))
        self.assertEqual(str(test_1_flatten), "[[~p, ~q, p]]")

    def test_cnf_flatten_2(self):
        test_2_flatten = flatten(cnf(nnf(ie(test_prop_2))))
        self.assertEqual(str(test_2_flatten), "[[~p1, ~p3], [~p1, p4], [p2, ~p3], [p2, p4]]")

    def test_dpll_1(self):
        s = Solver()
        res = dpll(test_prop_1)
        s.add(Not(Implies(res["p"], Implies(res["q"], res["p"]))))
        self.assertEqual(str(s.check()), "unsat")

    def test_dpll_2(self):
        s = Solver()
        res = dpll(test_prop_2)
        s.add(Not(Not(And(Or(res["p1"], Not(res["p2"])), Or(res["p3"], Not(res["p4"]))))))
        self.assertEqual(str(s.check()), "unsat")

    def test_dpll_concurrent_1(self):
        s = Solver()
        res = dpll_concurrent(test_prop_1)
        s.add(Not(Implies(res["p"], Implies(res["q"], res["p"]))))
        self.assertEqual(str(s.check()), "unsat")

    def test_dpll_concurrent_2(self):
        s = Solver()
        res = dpll_concurrent(test_prop_2)
        s.add(Not(Not(And(Or(res["p1"], Not(res["p2"])), Or(res["p3"], Not(res["p4"]))))))
        self.assertEqual(str(s.check()), "unsat")


if __name__ == '__main__':
    unittest.main()
