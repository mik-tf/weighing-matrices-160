# All Weighing Matrices of Order at Most 160 via Cyclotomic-Coset Pair Matching

Explicit construction and formal verification showing that a weighing matrix $W(n,k)$ ($n \times n$ matrix with entries in $\{0, 1, -1\}$ and $W W^{\mathsf T} = k I_n$) exists for every order $n \equiv 0 \pmod 4$ with $n \le 160$ and every weight $0 \le k \le n$. The orders 168 and 176 are closed as well, and the status of every weight at orders 164 to 200 is reported.

This paper continues *All Weighing Matrices of Order at Most 144* (https://doi.org/10.5281/zenodo.25026357).

## Main Results

- **All weighing matrices up to order 160:** a $W(n,k)$ exists for every $n \equiv 0 \pmod 4$ with $n \le 160$ and every $0 \le k \le n$ (`WM.weighing_le_160` in `lean/WM/Coverage.lean`). The orders up to 144 are the previous paper and order 160 is Koukouvinos and Seberry (1993, Theorem 3); both enter Lean as cited hypotheses.
- **Orders 148, 152 and 156:** closed with 265 explicit Goethals-Seidel quadruples (148 at order 148, 37 at order 152, 80 at order 156), one bordered Paley matrix ($q = 151$), doublings of $W(76,\cdot)$ and direct sums $W(76,k) \oplus W(80,k)$.
- **Orders 168 and 176:** closed with 67 further quadruples, Kronecker products and a twice skew-doubled Paley matrix (`WM.weighing_168`, `WM.weighing_176`).
- **Cyclotomic-coset pair matching:** adapting classical multiplier-orbit, sequence-compression, and hash-matching methods (Đoković, Golubitsky, and Kotsireas 2014; Đoković and Kotsireas 2015, 2018, 2019) to ternary sequences, each of the four sequences is required to be invariant, up to a sign character, under a small multiplicative subgroup modulo $n/4$, which makes the autocorrelation constant on orbits of shifts; pairs are then matched exhaustively in a meet-in-the-middle search. This found the last 32 weights at orders 148 to 156, where a GPU annealer had stalled.
- **Frontier 164 to 200:** of 1830 weights, 1243 follow from classical constructions, 307 are solved here and 280 remain open (`code/frontier_table.py` recomputes the table and states the classical rules).
- **Lean 4 without Mathlib:** core library only (v4.36.0), no `sorry`, no `native_decide`; all three theorems depend only on `propext`, `Classical.choice` and `Quot.sound`.

## Repository Contents

- `paper.md` / `weighing-matrices-160.pdf`: research manuscript.
- `intro/intro.md` / `intro/weighing-matrices-160-intro.pdf`: plain-language companion introduction.
- `figures/`, `intro/figures/`: the figures of the paper and of the introduction.
- `data/gs-witnesses-148-176.txt`: the 339 witness records used in the theorem (333 Goethals-Seidel quadruples and 6 Paley records).
- `data/gs-witnesses-frontier-164-196.txt`: frontier witnesses at orders 164 to 196, checked by script.
- `code/verify.py`: exact integer verifier for every witness record.
- `code/frontier_table.py`: recomputes the table of orders 164 to 200 from the stated classical rules and the data files.
- `code/gs_orbit_mitm4.c`, `code/gs_orbit_mitm5.c`, `code/orbit_mitm.py`: coset pair matchers.
- `code/gs_orbit_tabu.c`, `code/gs_rows_sa.c`, `code/gs_pair_sa.c`, `code/gs_pair_mitm.c`, `code/gs_bordered_sa.c`, `code/hjoin.c`: tabu, annealing and pairing search tools (usage in `code/README.md`).
- `code/gen_lean.py`: generator of the Lean witness files `lean/WM/Wit*.lean`.
- `lean/`: Lean 4 development (`lean/WM/`, `lean/AxiomCheck.lean`).

## Verification

```bash
python3 code/verify.py
# expected: 579 PASS, 0 FAIL; coverage: orders 148-160, 168, 176 complete

python3 code/frontier_table.py
# expected: the frontier table, ending in 'paper.md table: identical'

gcc -O3 -march=native -fopenmp code/gs_orbit_mitm4.c -o mitm4 -lm

cd lean
lake build
lake env lean AxiomCheck.lean
# expected for each theorem: [propext, Classical.choice, Quot.sound]
```

## Use of AI

Claude (Anthropic) and Gemini (Google) were used in December 2026, under the author's direction, for exploratory computation, search design, code, figures, checks, literature search and drafting.

## License

The manuscripts and figures are licensed under CC BY 4.0 (`LICENSE-paper.md`). The code and data are licensed under the MIT License (`LICENSE`).

Version 1.1, 2026-12-19.

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25106032.svg)](https://doi.org/10.5281/zenodo.25106032)
