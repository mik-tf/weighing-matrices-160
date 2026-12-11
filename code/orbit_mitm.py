#!/usr/bin/env python3
"""Orbit-reduced (cyclotomic / multiplier-invariant) Goethals-Seidel MITM search.

All four GS sequences A,B,C,D of length m are constant on the orbits of a
multiplier subgroup H <= Z_m^* acting on Z_m.  Then every PAF vector is
H-invariant, so the condition sum PAF = 0 only needs checking on nonzero
shift-orbit representatives.  Enumerate every orbit assignment in {-1,0,1}
(zero count <= 4m-k, PSD |X(w)|^2 <= k), then do a linear-hash meet in the
middle over pairs (A,B) + (C,D) and verify every hit exactly.

usage: orbit_mitm.py m k gens(comma) outdir [maxpairs]
"""
import sys, itertools, os
import numpy as np

m, k = int(sys.argv[1]), int(sys.argv[2])
gens = [int(g) for g in sys.argv[3].split(',')]
outdir = sys.argv[4]
MAXP = int(float(sys.argv[5])) if len(sys.argv) > 5 else int(2e9)

# subgroup H
H = {1}
while True:
    new = {(h * g) % m for h in H for g in gens} | H
    if new == H:
        break
    H = new
orbits, seen = [], set()
for x in range(m):
    if x in seen:
        continue
    o = sorted({(x * h) % m for h in H})
    seen |= set(o)
    orbits.append(o)
r = len(orbits)
sizes = np.array([len(o) for o in orbits])
PAIR = os.environ.get('PAIR') == '1'
Z = (2 if PAIR else 4) * m - k
print(f"m={m} k={k} |H|={len(H)} -1inH={(m-1) in H} orbits={r} sizes={sizes.tolist()} zeros={Z}", flush=True)
reps = [o[0] for o in orbits if o[0] != 0]

# enumerate assignments
M = np.zeros((r, m), dtype=np.int8)
for i, o in enumerate(orbits):
    M[i, o] = 1
seqs = []
CH = 3 ** min(r, 12)
vals = np.array([-1, 0, 1], dtype=np.int8)
lo = r - min(r, 12)
low = np.array(list(itertools.product((-1, 0, 1), repeat=r - lo)), dtype=np.int8)
lowz = ((low == 0) * sizes[lo:]).sum(1)
for hi in itertools.product((-1, 0, 1), repeat=lo):
    hz = sum(sizes[i] for i in range(lo) if hi[i] == 0)
    if hz > Z:
        continue
    sel = low[lowz + hz <= Z]
    X = np.hstack([np.tile(np.array(hi, dtype=np.int8), (len(sel), 1)), sel]) if lo else sel
    S = X.astype(np.int32) @ M.astype(np.int32)  # expanded sequences
    F = np.fft.fft(S, axis=1)
    P = (F.real ** 2 + F.imag ** 2)
    ok = P.max(1) <= k + 1e-6
    # canonical under negation: first nonzero orbit value positive
    if ok.any():
        seqs.append(S[ok].astype(np.int8))
S = np.vstack(seqs) if seqs else np.zeros((0, m), np.int8)
# negation canonical form is NOT applied to the list (signs matter between seqs)
N = len(S)
w = (S.astype(np.int32) ** 2).sum(1)
print(f"sequences after zero+PSD filter: {N}", flush=True)
if N == 0:
    sys.exit(0)
F = np.fft.fft(S.astype(np.float64), axis=1)
PAF = np.rint(np.fft.ifft(F.real ** 2 + F.imag ** 2, axis=1).real).astype(np.int64)
rng = np.random.default_rng(12345)
R = rng.integers(1, 2 ** 63, size=len(reps) + 1, dtype=np.uint64) | np.uint64(1)
with np.errstate(over='ignore'):
    h = (PAF[:, reps].astype(np.uint64) * R[:-1]).sum(1, dtype=np.uint64) + w.astype(np.uint64) * R[-1]
    target = np.uint64(k) * R[-1]
# canonical under negation of a whole sequence: S and -S have same PAF and weight,
# so keep one representative per (PAF,w) class for pairing; signs are free in GS.
_, uidx = np.unique(h, return_index=True)
S, h, w, PAF = S[uidx], h[uidx], w[uidx], PAF[uidx]
N = len(S)
print(f"distinct PAF classes: {N}  pairs={N*(N+1)//2:.3e}", flush=True)
os.makedirs(outdir, exist_ok=True)

def verify(seqs, kk):
    tot = sum(np.rint(np.fft.ifft(np.abs(np.fft.fft(X.astype(float))) ** 2).real).astype(int) for X in seqs)
    wt = sum(int((X.astype(int) ** 2).sum()) for X in seqs)
    return wt == kk and np.all(tot[1:] == 0)

def write(seqs, kk):
    fn = os.path.join(outdir, f"GS{m}_{kk}.txt")
    with open(fn, 'w') as f:
        f.write(f"{m} {kk}\n")
        for X in seqs:
            f.write(' '.join(str(int(v)) for v in X) + '\n')
    print(f"FOUND GS{m}_{kk} H={sorted(H)[:6]}.. -> {fn}", flush=True)

found = 0
if PAIR:
    # complementary pair A,B with PAF_A+PAF_B=0, weight k  ->  GS (A,B,A,B) of weight 2k
    pos = np.searchsorted(h, target - h)
    pos[pos >= N] = 0
    for p in np.nonzero(h[pos] == target - h)[0]:
        A, Bq = S[p], S[pos[p]]
        if verify((A, Bq), k):
            write((A, Bq, A, Bq), 2 * k); found = 1; break
elif N * (N + 1) // 2 <= MAXP:
    iu, ju = np.triu_indices(N)
    with np.errstate(over='ignore'):
        pk = h[iu] + h[ju]
        order = np.argsort(pk, kind='stable')
        pks = pk[order]
        tg = target - pks
    pos = np.searchsorted(pks, tg)
    pos[pos >= len(pks)] = 0
    hit = np.nonzero(pks[pos] == tg)[0]
    print(f"hash hits: {len(hit)}", flush=True)
    for t in hit:
        p, q = order[t], order[pos[t]]
        seqs = (S[iu[p]], S[ju[p]], S[iu[q]], S[ju[q]])
        if verify(seqs, k):
            write(seqs, k); found = 1; break
else:
    import subprocess
    jd = os.path.join(outdir, 'join'); os.makedirs(jd, exist_ok=True)
    tag = f"m{m}_k{k}_H{len(H)}_{gens[0]}"
    hf = os.path.join(jd, tag + '.h')
    h.astype(np.uint64).tofile(hf)
    B = int(os.environ.get('JB', '10')); TH = os.environ.get('JT', '8')
    print(f"chunked C join B={B} threads={TH}", flush=True)
    pr = subprocess.Popen([os.path.join(os.path.dirname(os.path.abspath(__file__)), 'hjoin'), hf, str(int(target)), str(B), TH],
                          stdout=subprocess.PIPE, text=True)
    nh = 0
    for line in pr.stdout:
        a = line.split()
        if a[0] != 'HIT': continue
        nh += 1
        seqs = tuple(S[int(x)] for x in a[1:5])
        if verify(seqs, k) and not found:
            write(seqs, k); found = 1
            pr.terminate(); break
    pr.wait(); os.remove(hf)
    print(f"hash hits: {nh}", flush=True)
print("done found=%d" % found)
