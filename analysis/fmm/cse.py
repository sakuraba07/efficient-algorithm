"""Greedy pairwise common-subexpression elimination for linear maps with rational coefficients.

A linear map is a list of rows, each a dict {input index: Fraction}. The greedy step picks the
most frequent pair (a, b, r) such that some rows contain c*x_a + c*r*x_b, introduces
t = x_a + r*x_b (one fused multiply-add) and rewrites those rows. Returns a straight-line program.
"""
import random
from collections import defaultdict


def _pairs(row):
    ks = sorted(row)
    for i in range(len(ks)):
        a = ks[i]
        for j in range(i + 1, len(ks)):
            b = ks[j]
            yield (a, b, row[b] / row[a])


def cse(rows, n_inputs, seed=None, noise=0.0):
    """rows: list of dict. Returns (prog, out) where prog is a list of (a, b, r) defining new
    variables n_inputs, n_inputs+1, ... as x_a + r*x_b and out is the rewritten rows."""
    rng = random.Random(seed)
    rows = [dict(r) for r in rows]
    count = defaultdict(int)
    where = defaultdict(set)
    for i, row in enumerate(rows):
        for p in _pairs(row):
            count[p] += 1
            where[p].add(i)
    prog = []
    nxt = n_inputs
    while True:
        best, bc = None, 1
        for p, c in count.items():
            if c > bc or (c == bc and best is not None and noise and rng.random() < noise):
                best, bc = p, c
        if best is None:
            break
        a, b, r = best
        t = nxt
        nxt += 1
        prog.append((a, b, r))
        for i in list(where[best]):
            row = rows[i]
            for p in _pairs(row):
                count[p] -= 1
                where[p].discard(i)
                if count[p] == 0:
                    del count[p]
                    del where[p]
            ca = row.pop(a)
            row.pop(b)
            row[t] = ca
            for p in _pairs(row):
                count[p] += 1
                where[p].add(i)
    return prog, rows


def cost(prog, rows):
    """Additions (each possibly fused with a scaling) of the program."""
    return len(prog) + sum(max(len(r) - 1, 0) for r in rows)
