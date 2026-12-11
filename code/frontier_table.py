#!/usr/bin/env python3
"""Recompute the table of the frontier orders 164 to 200 (paper, Section 8).

Usage, from the repository root:  python3 code/frontier_table.py

Prints the table and exits with code 1 if paper.md does not contain exactly
these lines. Standard library only.

"classical" counts the weights k of order n given by one of these rules:
  sum       W(a,k) and W(n-a,k) give W(n,k)
  product   W(a,k1) and W(n/a,k2) give W(n,k1*k2)   (Kronecker product)
  T-seq     W(4m, jm), j = 1..4, m odd <= 77: Baumert-Hall array with
            T-sequences of length m [Tur74, Djo10]
  skew      W(n, n-1) from a skew-Hadamard matrix, known for every
            n = 0 mod 4 below 276 [KS08]
  KS93      order 192 = 2^6 * 3 has every weight [KS93, Theorem 3]
The smaller matrices used by "sum" and "product" are: every weight at the
orders 4 | n <= 160 ([Per26] up to 144, this paper for 148 to 156, [KS93]
for 160), the identity W(n,1), W(2,2), and the Paley conference matrices
W(q+1,q) for a prime power q = 1 mod 4 [Pal33].

"solved here" counts the other weights that have a record in the data files
(each record is checked by code/verify.py). "open" is the rest.
"""
import sys

ORDERS = range(164, 201, 4)
DATA = ('data/gs-witnesses-148-176.txt',
        'data/gs-witnesses-frontier-164-196.txt')


def is_prime_power(q):
    for p in range(2, q + 1):
        if q % p == 0:          # p is the smallest prime factor
            while q % p == 0:
                q //= p
            return q == 1
    return False


def small(n, k):
    """Is W(n,k), k >= 1, one of the smaller matrices listed above?"""
    if k > n:
        return False
    if k == 1:
        return True
    if n % 4 == 0:
        return n <= 160
    if n == 2:
        return k == 2
    return k == n - 1 and (n - 1) % 4 == 1 and is_prime_power(n - 1)


def classical(n, k):
    if k == 0 or n == 192:      # zero matrix; KS93
        return True
    if k == n - 1:              # skew
        return True
    m = n // 4
    if m % 2 == 1 and m <= 77 and k % m == 0 and k // m <= 4:      # T-seq
        return True
    if any(small(a, k) and small(n - a, k) for a in range(1, n // 2 + 1)):
        return True             # sum
    return any(small(a, k1) and small(n // a, k // k1)             # product
               for a in range(2, n // 2 + 1) if n % a == 0
               for k1 in range(1, a + 1) if k % k1 == 0)


def solved_weights(paths):
    """Weights of the Goethals-Seidel records 'gs m k', by order 4m."""
    found = {}
    for path in paths:
        with open(path) as f:
            for line in f:
                t = line.split()
                if t and t[0] == 'gs':
                    found.setdefault(4 * int(t[1]), set()).add(int(t[2]))
    return found


def table():
    found = solved_weights(DATA)
    lines = ['| $n$ | weights | classical | solved here | open |',
             '|---|---|---|---|---|']
    total = [0, 0, 0, 0]
    opened = {}
    for n in ORDERS:
        known = {k for k in range(n + 1) if classical(n, k)}
        new = found.get(n, set()) - known
        opened[n] = sorted(set(range(n + 1)) - known - new)
        row = [n + 1, len(known), len(new), len(opened[n])]
        total = [a + b for a, b in zip(total, row)]
        lines.append('| %d | %d | %d | %d | %d |' % (n, *row))
    lines.append('| total | %d | %d | %d | %d |' % tuple(total))
    return lines, total, opened


def main():
    lines, total, opened = table()
    print('\n'.join(lines))
    print('open before this search: %d' % (total[0] - total[1]))
    for n, ks in opened.items():
        if ks:
            print('open at %d: %s' % (n, ' '.join(map(str, ks))))
    with open('paper.md', encoding='utf-8') as f:
        paper = f.read()
    same = '\n'.join(lines) in paper
    print('paper.md table: %s' % ('identical' if same else 'DIFFERENT'))
    return 0 if same else 1


if __name__ == '__main__':
    sys.exit(main())
