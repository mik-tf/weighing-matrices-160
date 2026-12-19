---
title: "Matching Halves: Every Weighing Matrix up to Order 160"
description: "A plain-language companion introduction to All Weighing Matrices of Order at Most 160 via Cyclotomic-Coset Pair Matching."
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
header_title: "Matching Halves"
---

**Abstract.** This companion introduction explains the ideas behind *All Weighing Matrices of Order at Most 160 via Cyclotomic-Coset Pair Matching*. We recall what a weighing matrix is and why the question "which sizes and weights exist?" is a natural relative of the Hadamard conjecture. We then explain how the three orders 148, 152 and 156, the last ones below 160 that were still open, were closed: by building each matrix from four short sequences, by asking those sequences to repeat a pattern under multiplication, and by finding them as two matching halves. Finally we describe how every answer is checked by an exact script and by the Lean proof assistant, and what remains open between 164 and 200.

**Keywords.** Weighing matrices; Hadamard conjecture; orders 148, 152 and 156; cyclotomic cosets; matching halves; exact check; Lean.

*Version 1.1, 2026-12-19. Archived at doi:10.5281/zenodo.25106032. This text is licensed under CC BY 4.0.*

# Introduction {#sec.intro}

Suppose you want to know the weights of $n$ small objects, and you own a two-pan balance. You could weigh each object on its own, once. But every reading carries a small random error, and there is a better plan: in each weighing put some objects on the left pan, some on the right, and leave the rest off the scale. Record the plan as a row of numbers, $+1$ for left, $-1$ for right and $0$ for off. After $n$ weighings the plan is an $n \times n$ table $W$ of entries $0$, $1$ and $-1$. Figure 1 shows one such weighing with four objects.

```{=latex}
\makeatletter\let\wmsavedfps\fps@figure\def\fps@figure{!h}\makeatother
```

![One weighing recorded as a row of signs: object 3 on the left pan ($+1$), objects 1 and 4 on the right pan ($-1$), object 2 off the scale ($0$). This is the second row of the matrix $W(4,3)$ below.](figures/fig_balance.png){width=8.5cm}

```{=latex}
\makeatletter\let\fps@figure\wmsavedfps\makeatother
```

The plan is easiest to undo when its rows are *orthogonal*: the dot product of any two different rows is zero. If moreover every row uses exactly $k$ objects, then
$$
W W^{\mathsf T} = k I ,
$$
where $I$ is the identity matrix, and solving for the weights takes nothing more than multiplying by $W^{\mathsf T}$ and dividing by $k$. Each error is then averaged over $k$ weighings instead of one. Such a table is called a *weighing matrix* $W(n,k)$: $n$ is its *order* and $k$ its *weight*. A small example of order 4 and weight 3 is
$$
\begin{pmatrix}
0 & 1 & 1 & 1 \\
-1 & 0 & 1 & -1 \\
-1 & -1 & 0 & 1 \\
-1 & 1 & -1 & 0
\end{pmatrix}.
$$
Check any two rows: three products, adding up to zero. Figure 2 draws the same matrix as a grid of colours next to its product with its own transpose.

```{=latex}
\makeatletter\let\wmsavedfps\fps@figure\def\fps@figure{!h}\makeatother
```

![The matrix $W(4,3)$ (orange $+1$, blue $-1$, white $0$), its transpose, and their product $3I$: weight 3 on the diagonal, zero everywhere else.](figures/fig_w43.png){width=10.6cm}

```{=latex}
\makeatletter\let\fps@figure\wmsavedfps\makeatother
```

When there are no zeros at all ($k = n$) the table is a *Hadamard matrix*. Hadamard matrices are believed to exist for every order divisible by 4, but this is the famous Hadamard conjecture, open for well over a century. The more general *weighing matrix conjecture* says that for every order $n$ divisible by 4 and every weight $k$ from $0$ to $n$ some $W(n,k)$ exists (see the survey [CK07]). Since it contains the Hadamard conjecture it cannot be settled in general by today's methods. What can be done is to settle it one order at a time.

# Where things stood {#sec.status}

To *close* an order $n$ means to give a $W(n,k)$ for every one of the $n + 1$ weights. Explicit tables of Macías-Quintero [MQ26] close every order divisible by 4 up to 108, a 1993 paper of Koukouvinos and Seberry [KS93] closes several larger orders including 160, and our earlier paper [Per26] closed every order up to 144. Below 160 that left three orders: 148, 152 and 156. At 148 only twelve weights were missing, but they were the hardest ones, high in the range, where a matrix has very few zeros and cannot be glued together from smaller pieces.

# Four short sequences instead of a big table {#sec.gs}

A table of order 156 has more than 24000 entries, far too many to search directly. In 1967 Goethals and Seidel [GS67] found a way to build such a table from just four short sequences $A$, $B$, $C$, $D$ of length $m = n/4$, here 39, with entries $0$, $\pm 1$. Orthogonality of the whole table then reduces to one condition on the sequences: for every cyclic shift $s \ne 0$, the sum
$$
\sum_{t} \bigl( A_t A_{t+s} + B_t B_{t+s} + C_t C_{t+s} + D_t D_{t+s} \bigr)
$$
must vanish, and for $s = 0$ it must equal $k$. Each sequence contributes its own *autocorrelation*, a list of numbers saying how well the sequence agrees with a shifted copy of itself, and the four lists must cancel.

A random search that improves the sequences step by step finds most weights quickly. Near the top of each order it gets stuck: in our runs a search on graphics cards stalled on 32 weights at orders 148 to 156.

# A pattern under multiplication {#sec.symmetry}

Building on established orbit-symmetry, sequence-compression, and hash-matching techniques from the literature on Goethals-Seidel arrays and complementary sequences (see Đoković, Golubitsky, and Kotsireas [DGK14] and Đoković and Kotsireas [DK15, DK19]), we ask for less freedom. The positions $0, 1, \dots, m-1$ of a sequence can be multiplied, not only shifted, if we compute modulo $m$. At $m = 39$, multiplying by 16 three times brings every position back to where it started, so the positions fall into small groups of three, such as $\{1, 16, 22\}$. We ask each sequence to take the same value on every group, up to a fixed sign rule. A sequence of length 39 is then described by 15 numbers instead of 39, and a short calculation shows that its autocorrelation takes only 7 different values instead of 38. The search space shrinks from $3^{39}$ choices per sequence to $3^{15}$, small enough to list completely.

# Matching two halves {#sec.match}

Listing all sequences is not yet enough: there are far too many quadruples. So we split the quadruple into two halves. For every pair $(A,B)$ we compute the 7 summed autocorrelation values, and the same for every pair $(C,D)$. A quadruple works exactly when the values of the second pair are the negatives of those of the first. Instead of trying every combination, we sort the second list into drawers by a short fingerprint of its values, and for each first pair we open only the one drawer that can contain its match, as in Figure 3.

![Matching two halves. Each pair $(A,B)$ on the left carries a short list of summed autocorrelation values; the pairs $(C,D)$ on the right are sorted into drawers by a fingerprint. For each left pair only one drawer is opened, and a pair there whose values are exactly the negatives gives a weighing matrix.](figures/fig_match.png){width=11.3cm}

Because the lists are complete, the search is *exhaustive* for the chosen pattern: when it finds nothing, no quadruple with that pattern exists. On a 32-core computer it found the weights the graphics cards had missed, closing 148, 152 and 156. With the same tools, together with classical constructions such as the quadratic-residue matrices of Paley [Pal33], the orders 168 and 176 are closed as well.

# Making sure it is right {#sec.check}

A search program can have bugs, so its answers are checked by tools that know nothing about the search. A short script rebuilds every matrix in exact integer arithmetic and multiplies it by its transpose: all 579 witnesses pass. And the coverage of the orders 148 to 160, 168 and 176 is a theorem of the Lean proof assistant [MU21], this time written using only Lean's core library. For each set of sequences, Lean's small trusted kernel computes the shift sums itself. The statement relies on the three standard axioms of Lean's logic and on two cited results that are assumed rather than re-proved inside Lean: the orders up to 144 [Per26] and the order 160 [KS93].

# What is still open {#sec.open}

We also ran the same tools on every order from 164 to 200. Of the 1830 weights there, 1243 follow from classical constructions and 307 were found by our search; 280 remain open, most of them at 180, 184, 188 and 200. At order 164 ten weights are missing, and the exhaustive search shows that none of them has a witness with the larger patterns we can list. Smaller patterns, or new ideas, will be needed.

# Use of AI {#sec.ai .unnumbered}

Claude (Anthropic) and Gemini (Google) were used in December 2026, under the author's direction, for drafting, figures and checks.

# Read the research paper {#sec.read-paper .unnumbered}

The precise statements, the proof that the pattern makes the autocorrelation repeat, the search details and costs, the full table for orders 164 to 200 and the Lean development appear in the companion research paper, *All Weighing Matrices of Order at Most 160 via Cyclotomic-Coset Pair Matching*, with code and data at https://github.com/mik-tf/weighing-matrices-160.

# References {#sec.references .unnumbered}

- **[CK07]** R. Craigen and H. Kharaghani, *Orthogonal designs*, in: C. J. Colbourn and J. H. Dinitz (eds.), Handbook of Combinatorial Designs, 2nd ed., Chapman and Hall/CRC, 2007.
- **[DGK14]** D. Ž. Đoković, O. Golubitsky, and I. S. Kotsireas, *Some new orders of Hadamard and skew-Hadamard matrices*, J. Combin. Des. **22** (2014), 270-277, doi:10.1002/jcd.21358.
- **[DK15]** D. Ž. Đoković and I. S. Kotsireas, *Compression of periodic complementary sequences and applications*, Des. Codes Cryptogr. **74** (2015), 365-377, doi:10.1007/s10623-013-9862-z.
- **[DK19]** D. Ž. Đoković and I. S. Kotsireas, *Computational methods for difference families in finite abelian groups*, Spec. Matrices **7** (2019), 127-141, doi:10.1515/spma-2019-0012.
- **[GS67]** J. M. Goethals and J. J. Seidel, *Orthogonal matrices with zero diagonal*, Canad. J. Math. **19** (1967), 1001-1010, doi:10.4153/CJM-1967-091-8.
- **[KS93]** C. Koukouvinos and J. Seberry, *Some new weighing matrices using sequences with zero autocorrelation function*, Australas. J. Combin. **8** (1993), 143-152.
- **[MQ26]** A. Macías-Quintero, *Explicit weighing matrices $W(n,k)$ for all $n \equiv 0 \pmod 4$ with $4 \le n \le 108$, and all $1 \le k \le n$*, preprint, arXiv:2610.33976 (2026).
- **[MU21]** L. de Moura and S. Ullrich, *The Lean 4 theorem prover and programming language*, in: Automated Deduction, CADE 28, LNCS 12699 (2021), 625-635, doi:10.1007/978-3-030-79876-5_37.
- **[Per26]** M. Perreault, *All Weighing Matrices of Order at Most 144*, 2026, doi:10.5281/zenodo.25026357.
- **[Pal33]** R. E. A. C. Paley, *On orthogonal matrices*, J. Math. Phys. **12** (1933), 311-320, doi:10.1002/sapm1933121311.

# Version history {#sec.version-history .unnumbered}

**Version 1.1 (19 December 2026).** Cited Đoković, Golubitsky, and Kotsireas [DGK14] and Đoković and Kotsireas [DK15, DK19] to present the multiplier-orbit reduction and matching step accurately as building on established symmetry and compression techniques, and stamped the Zenodo Concept DOI onto page 1. No mathematical claim changed.

**Version 1.0 (11 December 2026).** Initial public release.
