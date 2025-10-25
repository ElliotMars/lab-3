import time
from z3 import *


def n_queen(N=100, print_board=False):
    start_time = time.time()
    solver = Solver()

    # 创建棋盘布尔变量
    board = [[Bool(f'b_{i}_{j}') for j in range(N)] for i in range(N)]

    # 约束 1：每行恰好一个皇后
    for i in range(N):
        solver.add(PbEq([(board[i][j], 1) for j in range(N)], 1))

    # 约束 2：每列恰好一个皇后
    for j in range(N):
        solver.add(PbEq([(board[i][j], 1) for i in range(N)], 1))

    # 约束 3：每条对角线至多一个皇后
    for d in range(-N + 1, N):
        diag = [board[i][i - d] for i in range(N) if 0 <= i - d < N]
        if diag:
            solver.add(PbLe([(q, 1) for q in diag], 1))

    # 约束 4：每条反对角线至多一个皇后
    for d in range(2 * N - 1):
        adiag = [board[i][d - i] for i in range(N) if 0 <= d - i < N]
        if adiag:
            solver.add(PbLe([(q, 1) for q in adiag], 1))

    # 搜索所有解，只统计数量
    count = 0
    while solver.check() == sat:
        m = solver.model()
        count += 1

        if print_board:
            print(f"Solution {count}:")
            for i in range(N):
                row = ""
                for j in range(N):
                    if m.evaluate(board[i][j], model_completion=True):
                        row += "Q "
                    else:
                        row += ". "
                print(row)
            print()

        # 阻塞当前解
        block = []
        for i in range(N):
            for j in range(N):
                if m.evaluate(board[i][j], model_completion=True):
                    block.append(board[i][j])
                else:
                    block.append(Not(board[i][j]))
        solver.add(Not(And(block)))

    end_time = time.time()
    print(f"N={N}, Total solutions: {count}")
    print(f"Time taken: {end_time - start_time:.4f} seconds\n")


if __name__ == "__main__":
    # 测试 8-queen，并打印棋盘
    n_queen(8, print_board=True)
    # 92 solutions 0.3492s

    # 测试 100-queen，只统计数量，不打印棋盘
    n_queen(100, print_board=False)
    #3188 solutions 3903.0712s
