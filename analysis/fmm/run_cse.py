"""Run greedy CSE on U, V and W^T of a scheme saved by scheme_stats.py. Usage: run_cse.py S.npz"""
import sys
import time

sys.path.insert(0, __import__('os').path.dirname(__file__))
from fractions import Fraction

import numpy as np
from cse import cost, cse

d = np.load(sys.argv[1])
U, V, W = d['U'], d['V'], d['W']
def rows_of(X):
    return [{j: Fraction(float(X[i, j])).limit_denominator(1 << 20) for j in np.nonzero(X[i])[0]} for i in range(X.shape[0])]
tot = 0
for name, X in (('U', U), ('V', V), ('W^T', W.T)):
    rows = rows_of(X)
    naive = sum(len(r) - 1 for r in rows)
    t0 = time.time()
    prog, out = cse(rows, X.shape[1])
    c = cost(prog, out)
    tot += c
    print(f'{name}: naive {naive} -> greedy {c}  (new vars {len(prog)}, {time.time()-t0:.1f}s)', flush=True)
print('total', tot)
