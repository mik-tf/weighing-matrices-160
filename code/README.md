# Code

## Checking the results

- `verify.py`: independent exact-integer checker, needs Python 3 and
  `numpy`. It builds every Goethals-Seidel and bordered Paley matrix
  from `data/`, checks `W W^T = k I` exactly, then recomputes the
  coverage closure. Run from the repository root:

      python3 code/verify.py

  It exits 0 only if every witness passes and orders 148 to 160, 168
  and 176 are complete.

- `frontier_table.py`: recomputes the table of orders 164 to 200 (needs
  Python 3 only). The classical rules are listed at the top of the file.
  Run from the repository root:

      python3 code/frontier_table.py

  It exits 0 only if `paper.md` contains the same table.

- `gen_lean.py`: writes the Lean witness and coverage files in
  `lean/WM/` from `data/gs-witnesses-148-176.txt`:

      python3 code/gen_lean.py data/gs-witnesses-148-176.txt lean/WM

## Coset (multiplier-orbit) search

These C programs search for ternary Goethals-Seidel quadruples of
length `m` that are constant on the orbits of a subgroup `H` of the
units modulo `m`. Build each with GCC and OpenMP:

    gcc -O3 -march=native -fopenmp gs_orbit_mitm4.c -o mitm4 -lm
    gcc -O3 -march=native -fopenmp gs_orbit_mitm5.c -o mitm5 -lm
    gcc -O3 -march=native -fopenmp gs_orbit_tabu.c -o tabu -lm
    gcc -O3 -march=native -fopenmp hjoin.c -o hjoin

- `orbit_mitm.py m k gens outdir [maxpairs]`: enumerates orbit
  assignments, then meets in the middle on the periodic
  autocorrelations. Calls `hjoin` (built in the same directory) for
  large lists. `JB` (chunk bits) and `JT` (threads) are read from
  the environment.
- `gs_orbit_mitm4.c`: exhaustive four-row meet in the middle for one
  subgroup `<g>`, each row invariant under `<g>` with its own sign
  character. Usage:

      mitm4 m g M minroww threads k1 k2 ...

  Witnesses go to stdout, progress to stderr. A run that ends
  `DONE ... found=0` shows there is no solution of that symmetry type.
- `gs_orbit_mitm5.c`: the same with rows pooled from several
  subgroups (`mitm5 m g1,g2 ...`).
- `gs_orbit_tabu.c`: tabu search over the same orbit variables.
- `gs_bordered_sa.c`, `gs_pair_sa.c`, `gs_rows_sa.c`,
  `gs_pair_mitm.c`: annealing and random meet in the middle tools
  used on the open frontier weights (none of those runs succeeded).

Subgroups used for the witnesses: `{1,10,26}` for `m = 37`,
`{1,7,11}` for `m = 38`, `{1,16,22}` for `m = 39` (pass `10,26`,
`7,11` or `16,22` as `gens`).
