#!/usr/bin/env python3
"""Second, independent exact check of the weighing-matrix witnesses.

Run from the repository root with the two data files as arguments.

It shares no code with verify.py: no numpy, no matrix is built. Each record
is checked through periodic autocorrelations in plain integers.

  gs m k : the four rows are ternary, the sum of the four periodic
           autocorrelations is 0 at every nonzero shift, and the number of
           nonzero entries over all four rows is k (this is the Goethals
           Seidel condition W W^T = k I for the array on A, B, C, D).
  paley q: x has q-1 nonzero entries, sum 0, autocorrelation -1 at every
           nonzero shift (so the bordered matrix is a W(q+1, q)), and for
           q = 3 mod 4 x(-j) = -x(j) (so the skew border is skew).

Exit code 0 iff every record passes.
"""
import sys


def paf(a, s):
    m = len(a)
    return sum(a[i] * a[(i + s) % m] for i in range(m))


def gs_ok(m, k, rows):
    if len(rows) != 4 or any(len(r) != m for r in rows):
        return False
    if any(v not in (-1, 0, 1) for r in rows for v in r):
        return False
    if sum(v * v for r in rows for v in r) != k:
        return False
    return all(sum(paf(r, s) for r in rows) == 0 for s in range(1, m))


def paley_ok(q, rows):
    if len(rows) != 1 or len(rows[0]) != q:
        return False
    x = rows[0]
    if any(v not in (-1, 0, 1) for v in x) or sum(v * v for v in x) != q - 1:
        return False
    if sum(x) != 0 or any(paf(x, s) != -1 for s in range(1, q)):
        return False
    if q % 4 == 3 and any(x[(-j) % q] != -x[j] for j in range(q)):
        return False
    return True


def main(paths):
    ok = bad = 0
    recs = []
    for p in paths:
        cur = None
        for line in open(p):
            if line.startswith('#') or not line.strip():
                continue
            t = line.split()
            if t[0] in ('gs', 'paley'):
                cur = (t[0], list(map(int, t[1:])), [])
                recs.append(cur)
            else:
                cur[2].append(list(map(int, t)))
    for kind, hdr, rows in recs:
        good = gs_ok(hdr[0], hdr[1], rows) if kind == 'gs' else paley_ok(hdr[0], rows)
        if good:
            ok += 1
        else:
            bad += 1
            print('FAIL', kind, hdr)
    print(f'crosscheck: {ok} PASS, {bad} FAIL')
    return 0 if bad == 0 else 1


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
