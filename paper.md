---
title: "All Weighing Matrices of Order at Most 160 via Cyclotomic-Coset Pair Matching"
description: "We show that a weighing matrix W(n,k) exists for every order n divisible by 4 up to 160 and every weight 0 <= k <= n, and that orders 168 and 176 are closed as well. The new orders 148, 152 and 156 are closed with explicit Goethals-Seidel quadruples found by adapting classical multiplier-orbit and compression methods to an exhaustive meet-in-the-middle search, and the coverage statement is a theorem of Lean 4 without Mathlib."
author: "Michaël Perreault"
date: "2026-12-19"
format: "article"
mainfont: "Latin Modern Roman"
mainfontoptions: "SmallCapsFont=Latin Modern Roman Caps"
sansfont: "Latin Modern Sans"
monofont: "DejaVu Sans Mono"
greekfont: "cmunrm.otf"
greekfontoptions: "BoldFont=cmunbx.otf,ItalicFont=cmunti.otf,BoldItalicFont=cmunbi.otf"
toc: false
header_footer_policy: "all"
footer: "© 2026 Michaël Perreault · CC BY 4.0"
pageof: true
date_footer: "YYYY-MM-DD"
header_title: "All Weighing Matrices of Order at Most 160"
---

**Abstract.** A weighing matrix $W(n,k)$ is an $n \times n$ matrix with entries in $\{0, 1, -1\}$ such that $W W^{\mathsf T} = k I_n$. Building on the closure of all orders $n \equiv 0 \pmod 4$ with $n \le 144$ [Per26], we show that a $W(n,k)$ exists for every such order $n \le 160$ and every weight $0 \le k \le n$, and that the orders 168 and 176 are closed as well. Order 160 follows from [KS93]. The orders 148, 152 and 156 are closed with 265 explicit Goethals-Seidel quadruples of ternary sequences of length $n/4$, one Paley matrix, and direct sums and doublings of smaller weighing matrices; orders 168 and 176 use 67 further quadruples, Kronecker products and a twice skew-doubled Paley matrix. The hardest weights were found by *cyclotomic-coset pair matching*, adapting the classical multiplier-orbit, sequence-compression, and hash-matching methods of Đoković, Golubitsky, and Kotsireas [DGK14] and Đoković and Kotsireas [DK15, DK18, DK19] to ternary sequences: we require each of the four sequences to be invariant, up to a sign character, under a small subgroup $H$ of the units modulo $n/4$, which makes the periodic autocorrelation constant on orbits of shifts, and we match pairs of sequences in a meet-in-the-middle search keyed on a hash of the few remaining autocorrelation values. This search is exhaustive for the chosen symmetry type and ran on a 32-core CPU where a GPU annealer had stalled. Every witness is checked in exact integer arithmetic, and the coverage of orders 148 to 176 is a theorem of Lean 4, without Mathlib, that depends only on the standard axioms and on two cited hypotheses: the result of [Per26] for $n \le 144$ and [KS93] for $n = 160$. We also report the status of every weight at orders 164 to 200: 307 weights solved by the same methods and 280 still open.

**Keywords.** Weighing matrices; Goethals-Seidel array; periodic autocorrelation; cyclotomic cosets; meet-in-the-middle search; Lean 4.

*Version 1.1, 2026-12-19. Archived at doi:10.5281/zenodo.25106032. This work is licensed under CC BY 4.0; the accompanying code is MIT-licensed.*

# Introduction {#sec.intro}

A *weighing matrix* of order $n$ and weight $k$, written $W(n,k)$, is a square matrix $W$ of order $n$ with entries in $\{0, 1, -1\}$ and
$$
W W^{\mathsf T} = k I_n .
$$
Every row and column has exactly $k$ nonzero entries, and distinct rows are orthogonal. A $W(n,n)$ is a Hadamard matrix and a $W(n,n-1)$ with zero diagonal is a conference matrix. The standard reference is the chapter of Craigen and Kharaghani [CK07].

The weighing matrix conjecture asserts that a $W(4t,k)$ exists for every $t \ge 1$ and $0 \le k \le 4t$. It contains the Hadamard conjecture, so it is out of reach in general, but it can be settled order by order. We call an order $n$ *closed* when every weight $0 \le k \le n$ is realised by a cited theorem or an explicit matrix. Macías-Quintero [MQ26] gave explicit matrices for every order $n \le 108$, and our earlier paper [Per26] closed every order $n \le 144$. Here we continue to 160.

```{=latex}
\begin{theorem}[main theorem]\label{thm:main}
```

For every $n \equiv 0 \pmod 4$ with $n \le 160$ and every $0 \le k \le n$ a weighing matrix $W(n,k)$ exists. Moreover a $W(168,k)$ exists for every $0 \le k \le 168$ and a $W(176,k)$ exists for every $0 \le k \le 176$.

```{=latex}
\end{theorem}
```

<!-- statement
id: thm-main
label: PROVED
-->

```{=latex}
\begin{proof}
```

Every order $n \equiv 0 \pmod 4$ with $n \le 144$ is closed by [Per26], and order 160 by [KS93, Theorem 3]. For each of the remaining orders 148, 152, 156, 168 and 176, every weight $0 \le k \le n$ is realised in Section [5](#sec.results) by one of five routes: a Goethals-Seidel quadruple of ternary sequences (Section [3](#sec.gs)), the Paley matrix, a direct sum, a Kronecker product, or skew doubling of a skew Paley matrix, with all weights of the smaller orders taken from the closed orders above. Each quadruple and each Paley sequence is checked in exact integer arithmetic by two independent scripts (Section [7](#sec.cert)), 579 records with no failure, and the coverage count is recomputed by the first of them. The Lean development proves the same coverage from the same cited hypotheses.

```{=latex}
\end{proof}
```

The new orders are 148, 152, 156, 168 and 176; order 160 is closed by [KS93] and order 164 is still open (Section [8](#sec.frontier)). The formal version in Lean is
```
theorem weighing_le_160 (h : Prior144) (hKS : KS160) :
    ∀ n k, n % 4 = 0 → n ≤ 160 → k ≤ n → HasW n k
theorem weighing_168 (h : Prior144) :
    ∀ k, k ≤ 168 → HasW 168 k
theorem weighing_176 (h : Prior144) :
    ∀ k, k ≤ 176 → HasW 176 k
```
where `Prior144` is the statement of [Per26] (all orders up to 144) and `KS160` is the statement that order 160 is closed. Both are cited hypotheses, not formal proofs: `Prior144` itself rests on [MQ26] for $n \le 108$ and on [KS93] for several orders, and those parts are checked by script in [Per26] but not formalized. Everything else, including the Goethals-Seidel identity, the Paley construction, direct sums, Kronecker products, doubling and skew doubling, and the check of all 339 witness records used, is proved in Lean.

The main difficulty is a small number of weights near the top of each order. A stochastic search on the GPU found most of the quadruples at orders 148 to 156 but stalled on the last 32. These were found by the method of Section [4](#sec.coset), which adapts classical multiplier-orbit, autocorrelation-compression, and hash-matching techniques for Goethals-Seidel difference families and complementary sequences (Đoković, Golubitsky, and Kotsireas [DGK14]; Đoković and Kotsireas [DK15, DK18, DK19]) to ternary $(H, \chi)$-invariant sequences and pairs half-quadruples exhaustively. The same method closes 168 and 176 and solves 307 weights at orders 164 to 200.

Section [2](#sec.status) describes the status of the orders 148 to 160. Section [3](#sec.gs) recalls the Goethals-Seidel array and the parity obstruction. Section [4](#sec.coset) explains the coset method. Section [5](#sec.results) lists the routes for every order, Section [6](#sec.cost) the search cost, Section [7](#sec.cert) the certification, and Section [8](#sec.frontier) the frontier from 164 to 200.

# Status of the orders 148 to 160 {#sec.status}

After [Per26], every order $n \equiv 0 \pmod 4$ with $n \le 144$ is closed. Order 160 $= 2^5 \cdot 5$ is closed by [KS93, Theorem 3]. As far as we found (11 December 2026), none of the orders 148, 152 and 156 was closed in the literature, and [Per26] left all three open. We did not audit every individual weight against the online database [WMdb] and the older literature, so we make no claim that a particular $W(n,k)$ is new; the claim is that the orders are now closed, with a complete and checked list of witnesses.

Table 1 summarises how each of the four orders is covered.

| Order | Weights | How they are covered |
|---|---|---|
| 148 | 149/149 | 148 GS quadruples, $k = 0$ trivial |
| 152 | 153/153 | 37 GS, 1 Paley ($q = 151$), 114 from $W(76, \cdot)$, $k = 0$ trivial |
| 156 | 157/157 | 80 GS, 76 direct sums $W(76,k) \oplus W(80,k)$, $k = 0$ trivial |
| 160 | 161/161 | [KS93, Theorem 3] |

: Coverage of the orders 148 to 160. GS means a Goethals-Seidel quadruple (Section [3](#sec.gs)).

# Goethals-Seidel quadruples {#sec.gs}

Let $m \ge 1$ and let $A, B, C, D : \mathbb{Z}_m \to \{0, 1, -1\}$. We write $X$ also for the circulant matrix with entries $X_{ij} = X(j - i)$, and $R$ for the back-identity of order $m$. The Goethals-Seidel array [GS67] is
$$
G = \begin{pmatrix}
A & BR & CR & DR \\
-BR & A & D^{\mathsf T} R & -C^{\mathsf T} R \\
-CR & -D^{\mathsf T} R & A & B^{\mathsf T} R \\
-DR & C^{\mathsf T} R & -B^{\mathsf T} R & A
\end{pmatrix}.
$$
The periodic autocorrelation of $X$ at shift $s$ is $P_X(s) = \sum_{t \in \mathbb{Z}_m} X(t) X(t + s)$. Since circulants commute and $R X^{\mathsf T} R = X$, one has $G G^{\mathsf T} = \mathrm{diag}(S,S,S,S)$ with $S = AA^{\mathsf T} + BB^{\mathsf T} + CC^{\mathsf T} + DD^{\mathsf T}$, the circulant with first row $P_A + P_B + P_C + P_D$. Hence $G$ is a $W(4m,k)$ exactly when
$$
\sum_{X} P_X(0) = k, \qquad \sum_{X} P_X(s) = 0 \quad (s \ne 0), \tag{1}
$$
the sums running over $X \in \{A, B, C, D\}$. We call such a quadruple a *GS witness* for $(4m,k)$. Writing $w_X = P_X(0)$ for the number of nonzero entries and $s_X$ for the row sum, (1) implies
$$
\sum_X w_X = k, \qquad \sum_X s_X^2 = k, \qquad s_X \equiv w_X \pmod 2, \quad |s_X| \le w_X \le m. \tag{2}
$$

```{=latex}
\begin{lemma}[parity]\label{lem:parity}
```

If $m$ is even, there is no GS witness for $(4m, 4m - 1)$.

```{=latex}
\end{lemma}
```

<!-- statement
id: lem-parity
label: PROVED
-->

```{=latex}
\begin{proof}
```

Let $k = 4m - 1 \equiv 3 \pmod 4$. Since squares are $0$ or $1 \pmod 4$, exactly three row sums are odd. Since $w_X \le m$ and $\sum w_X = 4m - 1$, three weights equal $m$. If $m$ is even these three weights are even, so at least three row sums are even, a contradiction.

```{=latex}
\end{proof}
```

The lemma forces another construction for $k = n - 1$ at $n = 152$, $168$ and $176$, where $m = 38$, $42$ and $44$ are even. We use the Paley construction [Pal33]. For an odd prime $q$ let $\chi$ be the quadratic character of $\mathbb{Z}_q$ and $Q_{ab} = \chi(b - a)$. Bordering $Q$ by a zero corner, a row of ones and a column of $\pm 1$ gives a $W(q+1, q)$, which is skew when $q \equiv 3 \pmod 4$ and the column is $-1$. With $q = 151$ and $q = 167$ this gives $W(152,151)$ and $W(168,167)$. For a skew $W(n, n-1)$ $S$ the skew double
$$
\begin{pmatrix} S & S + I \\ S - I & -S \end{pmatrix}
$$
is a skew $W(2n, 2n-1)$. Starting from Paley $q = 43$ and doubling twice gives $W(176,175)$.

# Cyclotomic-coset pair matching {#sec.coset}

The search space for a GS witness at $m = 39$ has $3^{156}$ points. A stochastic search on the sum $E = \sum_{s \ne 0} \big(\sum_X P_X(s)\big)^2$ finds most weights quickly, but near the top of each order the landscape has many shallow local minima, and a GPU annealer stalled on 32 weights at orders 148 to 156. We therefore cut the space down by symmetry.

Restricting Goethals-Seidel base blocks to unions of multiplier-subgroup orbits, compressing periodic autocorrelations, and matching pairs via hashing are established methods in the literature on supplementary difference sets, Hadamard matrices, and complementary sequences. In particular, Đoković, Golubitsky, and Kotsireas [DGK14] combine cyclic Goethals-Seidel supplementary difference sets with hash-based matching, Đoković and Kotsireas [DK15] introduce periodic complementary sequence compression and further develop Goethals-Seidel difference-family and abelian-group compression search algorithms in [DK18, DK19], and Ben-Av, Dula, Goldberger, Kotsireas, and Strassler [BDGKS24] apply partitioned group actions directly to weighing matrices. Our cyclotomic-coset pair matcher is an adaptation of this orbit-compression and hash-matching framework to ternary sequences $X : \mathbb{Z}_m \to \{0, 1, -1\}$ equipped with sign characters $\chi : H \to \{\pm 1\}$.

Let $H \le \mathbb{Z}_m^{\times}$ be a subgroup and let $\chi : H \to \{\pm 1\}$ be a character. Call $X$ *$(H,\chi)$-invariant* if
$$
X(ht) = \chi(h)\, X(t) \qquad (h \in H,\ t \in \mathbb{Z}_m).
$$
Then $X$ is determined by its values on one representative of each $H$-orbit of $\mathbb{Z}_m$, and $X$ vanishes on every orbit where the condition is inconsistent (an orbit with $ht = t$ but $\chi(h) = -1$). Each of the four sequences may carry its own character.

```{=latex}
\begin{lemma}[orbit constancy]\label{lem:orbit}
```

If $X$ is $(H,\chi)$-invariant then $P_X(hs) = P_X(s)$ and $P_X(-s) = P_X(s)$ for all $h \in H$ and $s \in \mathbb{Z}_m$. Hence $P_X$ is constant on the orbits of $\pm H$ acting on the shifts.

```{=latex}
\end{lemma}
```

<!-- statement
id: lem-orbit
label: PROVED
-->

```{=latex}
\begin{proof}
```

Substituting $t = h u$, which permutes $\mathbb{Z}_m$, gives

$$
P_X(hs) = \sum_u X(hu) X(hu + hs) = \chi(h)^2 \sum_u X(u) X(u + s) = P_X(s).
$$

The symmetry $P_X(-s) = P_X(s)$ holds for every sequence.

```{=latex}
\end{proof}
```

So condition (1) needs to be checked only at one representative shift of each nonzero orbit of $\pm H$. If there are $D$ such orbits, a quadruple is a witness exactly when its four autocorrelation vectors, restricted to the $D$ representatives, sum to zero and the weights sum to $k$.

The case $m = 39$, $H = \langle 16 \rangle = \{1, 16, 22\}$, which we used at order 156, is drawn in Figure 1. The group $H$ fixes $0$, $13$ and $26$ and has twelve orbits of size 3 on the remaining residues, so a sequence is described by 15 values instead of 39. The group $\pm H$ has order 6 and splits the 38 nonzero shifts into $D = 7$ orbits: four orbits of six units, two orbits of six multiples of 3, and the orbit $\{13, 26\}$.

```{=latex}
\makeatletter\let\wmsavedfps\fps@figure\def\fps@figure{!hb}\makeatother
```

![The orbits of $H = \{1,16,22\}$ acting by multiplication on $\mathbb{Z}_{39}$. Each triangle is an orbit of size 3; the orbit $\{1,16,22\}$ is shaded blue (solid) and its negative $\{17,23,38\}$ red (dashed). Squares mark the fixed points $0$, $13$ and $26$. An $(H,\chi)$-invariant sequence is determined by its values on the 15 orbits.](figures/fig_orbits.png){width=6.4cm}

<!-- audio-description
Fifteen small triangles, each joining three numbers that form one orbit of the multiplier group on the integers modulo 39. One orbit is shaded blue and solid, and its negative is drawn red and dashed. Three squares mark the fixed points 0, 13 and 26.
-->

```{=latex}
\makeatletter\let\fps@figure\wmsavedfps\makeatother
```

With this reduction, a quadruple is found by matching two pairs, which is the meet-in-the-middle step. Fix $H$, the characters, a weight set $K$ and a minimum weight per sequence. Enumerate every assignment of $\{0, 1, -1\}$ to the orbits of one sequence (fixing the sign of the first nonzero orbit, since $X$ and $-X$ have the same autocorrelation), and record its weight and its autocorrelation $p \in \mathbb{Z}^D$ at the representative shifts. Form the list of pairs $(A,B)$ with vector $p_A + p_B$ and the list of pairs $(C,D)$ with vector $p_C + p_D$. A witness is a pair from each list with
$$
p_A + p_B + p_C + p_D = 0, \qquad w_A + w_B + w_C + w_D \in K .
$$
To find matches without comparing all pairs we use a linear hash $h(p) = \sum_d c_d\, p_d \bmod M$ with random coefficients $c_d$, bucket the $(C,D)$ list by $h$, and look up the bucket $-h(p_A + p_B) \bmod M$ for each $(A,B)$; candidates in the bucket are checked exactly. As in the Schroeppel-Shamir method, the two half-lists are produced on the fly from the single-sequence list, so memory grows with the number of pairs in a bucket rather than with the product of the lists. The search is exhaustive: if it reports nothing, no witness of the chosen symmetry type exists. We used $H = \{1, 10, 26\}$ for $m = 37$ ($D = 6$), $H = \{1, 7, 11\}$ for $m = 38$ and $H = \{1, 16, 22\}$ for $m = 39$.

Two variants complement the exact matcher. In the first, each sequence is allowed its own subgroup, and the match key is the autocorrelation at all shifts $1 \le s \le m/2$. In the second, a tabu search moves inside the invariant space, flipping the sign of an orbit or exchanging a zero orbit with a nonzero orbit of the same size, and minimises $E$. The tabu search is not exhaustive, but it reaches symmetry types whose lists are too large to enumerate.

# Results and coverage {#sec.results}

All witnesses are in `data/gs-witnesses-148-176.txt`: 333 GS records (149 at $m = 37$, one of them the zero quadruple for $k = 0$, 37 at $m = 38$, 80 at $m = 39$, 31 at $m = 42$ and 36 at $m = 44$) and 6 Paley sequences ($q = 5, 13, 41, 43, 151, 167$). Table 2 gives the route used for each weight. Here $W(76,\cdot)$, $W(80,\cdot)$, $W(84,\cdot)$ and $W(88,\cdot)$ and the small Kronecker factors come from the hypothesis `Prior144`.

| Order | GS | Paley or skew | Classical routes from smaller orders |
|--|---|---|------|
| 148 | 148 | none | none |
| 152 | 37 (odd $k$, 77 to 149) | $W(152,151)$, $q = 151$ | 76 doublings $W(2,2) \otimes W(76,k/2)$; 38 sums $W(76,k) \oplus W(76,k)$ (odd $k \le 75$) |
| 156 | 80 ($k$ from 77 to 156) | none | 76 sums $W(76,k) \oplus W(80,k)$ |
| 168 | 31 | $W(168,167)$, $q = 167$ | 84 doublings, 42 sums, 10 Kronecker products |
| 176 | 36 | $W(176,175)$, skew double twice of $q = 43$ | 88 doublings, 44 sums, 7 Kronecker products |

: Routes by order, with $k = 0$ (the zero matrix) omitted. Every count is checked in Lean.

Table 2 shows that the direct Goethals-Seidel search carries the entire burden at order 148 and the upper half of order 156, whereas the orders divisible by eight rely heavily on doublings, direct sums, and Kronecker products from smaller closed orders. In particular, the Kronecker products at order 168 are $W(6,5) \otimes W(28,a)$ with $k = 5a$, $W(12,a) \otimes W(14,13)$ with $k = 13a$, and $W(4,a) \otimes W(42,41)$ with $k = 41a$, where $W(6,5)$, $W(14,13)$ and $W(42,41)$ are bordered Paley matrices for $q = 5, 13, 41$; at order 176 they are $W(4,3) \otimes W(44,a)$ with $k = 3a$. The resulting ladder of closed orders up to 200 is shown in Figure 2.

```{=latex}
\makeatletter\let\wmsavedfps\fps@figure\def\fps@figure{!h}\makeatother
```

![Closed orders $n \equiv 0 \pmod 4$ up to 200, one cell per order. Light gray: closed by the explicit tables of [MQ26]; mid gray: closed in [Per26] or by classical families, including 160 and 192; blue: closed in this paper. White cells are open; the number is the count of open weights after our search (Section 8).](figures/fig_ladder.png){width=14.4cm}

<!-- audio-description
A grid with one cell per order divisible by four, up to 200. Light gray cells are closed by earlier explicit tables, mid gray cells by earlier work or classical families, and blue cells are closed in this paper. White cells are still open and carry the count of open weights.
-->

```{=latex}
\makeatletter\let\fps@figure\wmsavedfps\makeatother
```

The figure shows that above 160 the closed orders are no longer an interval: 164 has ten open weights while 168 and 176 are closed. Orders divisible by 8 are easier because doubling a $W(n/2, k/2)$ already covers all even weights, which leaves only the odd weights to the search.

# Search cost {#sec.cost}

The witnesses were found in several campaigns, listed in Figure 3. GPU work ran on rented A100 and L4 cards and is measured in Colab compute units (CU); CPU work ran on one 32-core workstation and is measured in wall time.

```{=latex}
\makeatletter\let\wmsavedfps\fps@figure\def\fps@figure{!h}\makeatother
```

![Witnesses found per search campaign, with the cost of each. Orange: GPU stochastic search; blue: CPU coset search (Section 4). Costs are in different units and are not directly comparable; the coset runs at orders 148 to 156 were not timed.](figures/fig_cost.png){width=15.5cm}

<!-- audio-description
A bar chart with one bar per search campaign, showing how many witnesses it found and what it cost. Orange bars are the GPU stochastic searches and blue bars are the CPU coset searches. The costs use different units, so the bars are not directly comparable.
-->

```{=latex}
\makeatletter\let\fps@figure\wmsavedfps\makeatother
```

The comparison is uneven, and we state it with care. The first GPU wave found 65 quadruples for 15.08 CU, with 12.6 to 63 seconds per weight once a weight was within reach. A second pass with a tabu search and a stronger zero-pattern filter found 24 more for 51.28 CU, and a later GPU pass closed $W(148,134)$ and $W(152,131)$. The last 32 weights at orders 148 to 156 (5 at 148, 6 at 152, 21 at 156) were found by the coset tools on the CPU; we did not record their run times. At orders 164 to 200 the coset scout found 284 witnesses in about 33 minutes on 32 cores, in three rounds of short jobs (1901 jobs of 8 s, 721 of 30 s, 609 of 45 s), and a longer push found 14 more; a short A100 test of the same search (0.81 CU) was slower than the CPU. Two GPU runs of 57.64 CU in total then found 9 further witnesses at order 164. In our runs, once a symmetry type contained a witness, the coset search reached it far faster than the unrestricted GPU search, but we have no per-weight timings to put the two on one scale.

# Certification {#sec.cert}

Every record is checked by `code/verify.py` in exact integer arithmetic: it rebuilds the GS array or the bordered Paley matrix, checks that the entries are in $\{0, 1, -1\}$, and checks $W W^{\mathsf T} = k I$ entry by entry. It also checks that the routes of Table 2 cover every weight. On the two data files together it reports 579 PASS and 0 FAIL, and it confirms that orders 148 to 160, 168 and 176 are complete.

The Lean 4 development [MU21] has 8626 lines and uses only the Lean core library (version 4.36.0), without Mathlib. It defines
```
structure IsW (n k : Nat) (W : Nat → Nat → Int) : Prop where
  tern : ∀ i j, i < n → j < n → Tern (W i j)
  gram : ∀ i j, i < n → j < n →
    sumN n (fun l => W i l * W j l) =
      if i = j then (k : Int) else 0
def HasW (n k : Nat) : Prop := ∃ W, IsW n k W
```
and proves the general facts: the Goethals-Seidel identity for any ternary quadruple whose summed autocorrelation vanishes (`gs_hasW`), the Paley bordering for any sequence with the right character sums (`palOK_hasW`, `bord_skew`), direct sums (`HasW.dsum`), Kronecker products (`HasW.kron`), doubling (`HasW.double`) and skew doubling (`skewDouble`). The witness files are translated by `code/gen_lean.py` into Lean definitions; for each one the autocorrelation condition and ternarity are proved by `decide +kernel`, which evaluates in the kernel and so adds no axiom. The theorem `weighing_le_160` then dispatches every pair $(n,k)$ to `Prior144`, `KS160` or one of the routes of Table 2. No `sorry`, `native_decide` or `axiom` occurs, and
```
'WM.weighing_le_160' depends on axioms:
  [propext, Classical.choice, Quot.sound]
'WM.weighing_168' depends on axioms:
  [propext, Classical.choice, Quot.sound]
'WM.weighing_176' depends on axioms:
  [propext, Classical.choice, Quot.sound]
```
The two hypotheses are exactly what we do not formalize: `Prior144`, the content of [Per26] and through it of [MQ26] and [KS93], and `KS160`, the case $n = 160$ of [KS93].

# The frontier from 164 to 200 {#sec.frontier}

We ran the same tools on every order from 164 to 200. Table 3 lists, for each order, the weights covered by classical routes from smaller orders, the weights solved by our search, and those still open.

A weight $k$ counts as classical if $k = 0$ or if one of the following gives a $W(n,k)$: a direct sum or a Kronecker product (this includes doubling) of smaller weighing matrices, namely all weights at the orders $n' \equiv 0 \pmod 4$ with $n' \le 160$, the identity, $W(2,2)$ and the Paley conference matrices $W(q+1,q)$ for prime powers $q \equiv 1 \pmod 4$ [Pal33]; a Baumert-Hall array with T-sequences of odd length $m = n/4 \le 77$, which gives $k = jm$ for $j \le 4$ [Tur74; Djo10]; a skew-Hadamard matrix, which gives $k = n-1$ and is known for every $n \equiv 0 \pmod 4$ below 276 [KS08]. Order $192 = 2^6 \cdot 3$ has every weight by [KS93, Theorem 3].

| $n$ | weights | classical | solved here | open |
|---|---|---|---|---|
| 164 | 165 | 87 | 68 | 10 |
| 168 | 169 | 138 | 31 | 0 |
| 172 | 173 | 89 | 82 | 2 |
| 176 | 177 | 141 | 36 | 0 |
| 180 | 181 | 97 | 8 | 76 |
| 184 | 185 | 140 | 6 | 39 |
| 188 | 189 | 97 | 0 | 92 |
| 192 | 193 | 193 | 0 | 0 |
| 196 | 197 | 104 | 76 | 17 |
| 200 | 201 | 157 | 0 | 44 |
| total | 1830 | 1243 | 307 | 280 |

: Status of the orders 164 to 200. "Classical" counts the weights given by the rules listed in the text; it is recomputed by `code/frontier_table.py`.

Before our search 587 weights were open; 307 are solved and 280 remain. The open weights at 164 are $k = 135, 140, 145, 149$ and $155$ to $160$, and at 172 they are $k = 167, 168$. For 164 the exact matcher proves that no witness exists in which every sequence is invariant under a subgroup of order at least 4, and for $W(172,167)$ and $W(172,168)$ none exists with subgroups of order at least 3. Order-2 subgroups give lists too large for the matcher, and the GPU search on the full space stalls at summed squared autocorrelation between 2 and 10. At 188, where $m = 47$ is prime and $\mathbb{Z}_{47}^{\times}$ has few small subgroups, no weight was solved.

These negative results are limited. Exhaustive means exhaustive for one symmetry type only, so they say nothing about witnesses without that symmetry, nor about constructions other than the Goethals-Seidel array. The frontier records are checked by `code/verify.py` but are not part of the Lean statement.

# Code and data {#sec.code .unnumbered}

The code and data are archived at https://github.com/mik-tf/weighing-matrices-160 (DOI: 10.5281/zenodo.25106032). The witnesses are in `data/gs-witnesses-148-176.txt` (used in the theorem) and `data/gs-witnesses-frontier-164-196.txt` (frontier, checked by script). The exact checker is `code/verify.py`, and `code/frontier_table.py` recomputes Table 3. The search programs are in `code/`, and `code/README.md` gives the usage of each:

- coset matchers: `gs_orbit_mitm4.c`, `gs_orbit_mitm5.c`;
- coset tabu search: `gs_orbit_tabu.c`;
- annealing and pairing tools: `gs_rows_sa.c`, `gs_pair_sa.c`, `gs_pair_mitm.c`, `gs_bordered_sa.c`, `hjoin.c`.

The Lean development is in `lean/`. To reproduce:
```
python3 code/verify.py
python3 code/frontier_table.py
gcc -O3 -march=native -fopenmp \
    code/gs_orbit_mitm4.c -o mitm4 -lm
cd lean && lake build && lake env lean AxiomCheck.lean
```
The first command should print 579 PASS and 0 FAIL, and the last should print the three axiom lines of Section [7](#sec.cert). The Lean files under `lean/WM/Wit*.lean` are generated by `python3 code/gen_lean.py data/gs-witnesses-148-176.txt lean/WM`.

# Acknowledgements {#sec.ack .unnumbered}

We are grateful to A. Macías-Quintero for the explicit tables in [MQ26], on which this work builds.

# Use of AI {#sec.ai .unnumbered}

Claude (Anthropic) and Gemini (Google) were used in December 2026, under the author's direction, for exploratory computation, search design, code, figures, checks, literature search and drafting.

# References {#sec.references .unnumbered}

- **[BDGKS24]** R. Ben-Av, G. Dula, A. Goldberger, I. Kotsireas, and Y. Strassler, *New weighing matrices via partitioned group actions*, Discrete Math. **347** (2024), 113908, doi:10.1016/j.disc.2024.113908.
- **[CK07]** R. Craigen and H. Kharaghani, *Orthogonal designs*, in: C. J. Colbourn and J. H. Dinitz (eds.), Handbook of Combinatorial Designs, 2nd ed., Chapman and Hall/CRC, 2007.
- **[DGK14]** D. Ž. Đoković, O. Golubitsky, and I. S. Kotsireas, *Some new orders of Hadamard and skew-Hadamard matrices*, J. Combin. Des. **22** (2014), 270-277, doi:10.1002/jcd.21358.
- **[Djo10]** D. Z. Djokovic, *On the base sequence conjecture*, preprint, arXiv:1003.1454 (2010).
- **[DK15]** D. Ž. Đoković and I. S. Kotsireas, *Compression of periodic complementary sequences and applications*, Des. Codes Cryptogr. **74** (2015), 365-377, doi:10.1007/s10623-013-9862-z.
- **[DK18]** D. Ž. Đoković and I. S. Kotsireas, *Goethals-Seidel difference families with symmetric or skew base blocks*, Math. Comput. Sci. **12** (2018), 373-388, doi:10.1007/s11786-018-0381-1.
- **[DK19]** D. Ž. Đoković and I. S. Kotsireas, *Computational methods for difference families in finite abelian groups*, Spec. Matrices **7** (2019), 127-141, doi:10.1515/spma-2019-0012.
- **[GS67]** J. M. Goethals and J. J. Seidel, *Orthogonal matrices with zero diagonal*, Canad. J. Math. **19** (1967), 1001-1010, doi:10.4153/CJM-1967-091-8.
- **[KS08]** C. Koukouvinos and S. Stylianou, *On skew-Hadamard matrices*, Discrete Math. **308** (2008), 2723-2731, doi:10.1016/j.disc.2006.06.037.
- **[KS93]** C. Koukouvinos and J. Seberry, *Some new weighing matrices using sequences with zero autocorrelation function*, Australas. J. Combin. **8** (1993), 143-152, https://ajc-new.maths.uq.edu.au/pdf/8/ocr-ajc-v8-p143.pdf.
- **[MQ26]** A. Macías-Quintero, *Explicit weighing matrices $W(n,k)$ for all $n \equiv 0 \pmod 4$ with $4 \le n \le 108$, and all $1 \le k \le n$*, preprint, arXiv:2610.33976 (2026).
- **[MU21]** L. de Moura and S. Ullrich, *The Lean 4 theorem prover and programming language*, in: Automated Deduction, CADE 28, LNCS 12699 (2021), 625-635, doi:10.1007/978-3-030-79876-5_37.
- **[Per26]** M. Perreault, *All Weighing Matrices of Order at Most 144*, 2026, doi:10.5281/zenodo.25026357.
- **[Pal33]** R. E. A. C. Paley, *On orthogonal matrices*, J. Math. Phys. **12** (1933), 311-320, doi:10.1002/sapm1933121311.
- **[Tur74]** R. J. Turyn, *Hadamard matrices, Baumert-Hall units, four-symbol sequences, pulse compression, and surface wave encodings*, J. Combin. Theory Ser. A **16** (1974), 313-333, doi:10.1016/0097-3165(74)90056-9.
- **[WMdb]** *Online database of weighing matrices*, https://cargo.wlu.ca/AWM/LengthByWeight.html (accessed 11 December 2026).

# Version history {#sec.version-history .unnumbered}

**Version 1.1 (19 December 2026).** Added citations to Đoković, Golubitsky, and Kotsireas [DGK14], Đoković and Kotsireas [DK15, DK18, DK19], and Ben-Av, Dula, Goldberger, Kotsireas, and Strassler [BDGKS24] on multiplier-orbit reductions, sequence compression, hash-based matching, and partitioned group actions for Goethals-Seidel difference families and weighing matrices. Reframed the $(H, \chi)$-invariant autocorrelation compression and meet-in-the-middle search in the Abstract, Introduction, Section 4, and companion introduction explicitly as an adaptation of these classical orbit and compression methods. Stamped the Zenodo Concept DOI (`10.5281/zenodo.25106032`) onto page 1 of both PDFs and verified display-element layout. No theorem, witness record, Lean proof, or frontier count changed.

**Version 1.0.1 (11 December 2026).** Added the Zenodo Concept DOI (`10.5281/zenodo.25106032`) to the manuscript, metadata, and repository records.

**Version 1.0 (11 December 2026).** Initial public release.
