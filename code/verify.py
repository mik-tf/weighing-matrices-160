#!/usr/bin/env python3
"""Independent exact-integer verifier for the weighing-matrix witnesses.

Usage (from the repository root; with no arguments both data files are read):
    python3 code/verify.py [data/gs-witnesses-148-176.txt
                            data/gs-witnesses-frontier-164-196.txt]

1. Every 'gs m k' record: build the 4m x 4m Goethals-Seidel matrix and
   check W W^T = k I with exact integers (numpy int64, entries |.| <= 4m).
2. Every 'paley q' record: build the bordered matrix and check
   W W^T = q I, and skewness (W^T = -W) for q = 3 mod 4.
3. Coverage: for each order n in 148..200 with n = 0 mod 4, count the
   weights k that follow from the witnesses plus three closure rules
   (direct sum, Kronecker product, skew doubling) and the cited results
   W(n, k) for all 4 | n <= 144 [Per26] and n = 160 [KS93].
Exit code 0 iff no witness fails and orders 148..160, 168, 176 are full.
"""
import sys
import numpy as np


def read(path):
    recs, cur = [], None
    for line in open(path):
        if line.startswith('#') or not line.strip():
            continue
        t = line.split()
        if t[0] in ('gs', 'paley'):
            cur = [t[0], list(map(int, t[1:])), []]
            recs.append(cur)
        else:
            cur[2].append(list(map(int, t)))
    return recs


def circ(a):
    m = len(a)
    return np.array([[a[(j - i) % m] for j in range(m)] for i in range(m)],
                    dtype=np.int64)


def gs_matrix(A, B, C, D):
    m = len(A)
    R = np.fliplr(np.eye(m, dtype=np.int64))
    A, B, C, D = map(circ, (A, B, C, D))
    return np.block([
        [A, B @ R, C @ R, D @ R],
        [-B @ R, A, D.T @ R, -C.T @ R],
        [-C @ R, -D.T @ R, A, B.T @ R],
        [-D @ R, C.T @ R, -B.T @ R, A]])


def bordered(x, eps):
    q = len(x)
    W = np.zeros((q + 1, q + 1), dtype=np.int64)
    W[0, 1:] = 1
    W[1:, 0] = eps
    W[1:, 1:] = circ(x)
    return W


def ok_w(W, k):
    n = len(W)
    return (np.isin(W, (-1, 0, 1)).all()
            and (W @ W.T == k * np.eye(n, dtype=np.int64)).all())


def main(paths):
    fails, n_ok = 0, 0
    wit = {}        # order -> set of weights with a direct witness
    skew = set()    # orders with a verified skew W(n, n-1)
    for p in paths:
        for kind, hdr, rows in read(p):
            if kind == 'gs':
                m, k = hdr
                good = len(rows) == 4 and all(len(r) == m for r in rows) \
                    and ok_w(gs_matrix(*rows), k)
                n = 4 * m
            else:
                q, = hdr
                x = rows[0]
                n, k = q + 1, q
                good = len(x) == q and ok_w(bordered(x, 1), q)
                if good and q % 4 == 3:
                    S = bordered(x, -1)
                    if ok_w(S, q) and (S.T == -S).all():
                        skew.add(n)
                    else:
                        good = False
            if good:
                n_ok += 1
                wit.setdefault(n, set()).add(k)
            else:
                fails += 1
                print(f'FAIL {kind} {hdr}')
    print(f'witnesses: {n_ok} PASS, {fails} FAIL')

    # Coverage by closure.
    have = {n: set(range(n + 1)) for n in range(4, 145, 4)}  # Per26 (doi:10.5281/zenodo.25026357)
    have[160] = set(range(161))                              # KS93
    have[2] = {0, 1, 2}
    have[1] = {0, 1}
    for n, ks in wit.items():
        have.setdefault(n, {0}).update(ks)
    for n in sorted(skew):          # skew doubling: S -> W(2n, 2n-1)
        while 2 * n <= 200:
            n *= 2
            have.setdefault(n, {0}).add(n - 1)
    for n in range(2, 201):
        cur = have.setdefault(n, {0})
        for a in range(1, n // 2 + 1):           # direct sum
            if a in have and n - a in have:
                cur |= have[a] & have[n - a]
        for a in range(2, n):                    # Kronecker product
            if n % a == 0 and a in have and n // a in have:
                cur |= {x * y for x in have[a] for y in have[n // a]}
    full = True
    for n in range(148, 201, 4):
        c = len(have[n])
        print(f'order {n}: {c}/{n + 1} weights')
        if n in (148, 152, 156, 160, 168, 176) and c != n + 1:
            full = False
    print('coverage: orders 148-160, 168, 176 complete' if full
          else 'coverage: INCOMPLETE')
    return 0 if fails == 0 and full else 1


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:] or ['data/gs-witnesses-148-176.txt',
                                   'data/gs-witnesses-frontier-164-196.txt']))
