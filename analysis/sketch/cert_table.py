"""Table of smallest certified m = s*b (float model of the Lean certificate) vs the universal rule."""
import math
import sys

from sparsestack_cert import min_b, prescription

QMAX = 60


def main():
    delta = 0.01
    for d in (10, 100, 1000):
        for eps in (0.25, 0.5, 0.9):
            q0, s0, b0, m0 = prescription(d, delta, eps)
            cells = []
            for s in (4, 8, 16, 32, 64, 128, 256):
                b = min_b(d, s, eps, delta)
                cells.append(f'{s}:{s * b / d:.0f}d' if b else f'{s}:-')
            print(f'd={d:5d} eps={eps:4}: rule s={s0} m={m0 / d:.0f}d | ' + ' '.join(cells),
                  flush=True)


if __name__ == '__main__':
    sys.exit(main())
