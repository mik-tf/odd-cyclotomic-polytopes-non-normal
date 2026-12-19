---
title: "Non-normality of all odd cyclotomic polytopes with at least three distinct prime factors"
description: "We prove that for every odd integer m with at least three distinct prime factors, the cyclotomic polytope C_m is not normal, settling the odd case via a uniform closed-form Z_2 x Z_2 block construction (discovered computationally, verified purely algebraically), Bernstein barycentric positivity, 14 Lean 4 algebraic checks, and exact Q(zeta_m) checks up to C_4199."
author: "Michaël Perreault"
date: "2026-12-19"
format: "article"
mainfont: "Latin Modern Roman"
mainfontoptions: "SmallCapsFont=Latin Modern Roman Caps"
sansfont: "Latin Modern Sans"
monofont: "Latin Modern Mono"
greekfont: "cmunrm.otf"
greekfontoptions: "BoldFont=cmunbx.otf,ItalicFont=cmunti.otf,BoldItalicFont=cmunbi.otf"
toc: false
header_footer_policy: "all"
footer: "© 2026 Michaël Perreault · CC BY 4.0"
pageof: true
date_footer: "YYYY-MM-DD"
header_title: "Non-normality of all odd cyclotomic polytopes with three distinct primes"
---

*Corresponding author: Michaël Perreault, independent researcher, ORCID 0009-0003-0017-7658. Archived at https://doi.org/10.5281/zenodo.24962130.*

**Abstract.** The cyclotomic polytope $C_m = \mathrm{conv}(\mu_m) \subset \mathbb{Z}[\zeta_m] \otimes \mathbb{R} \cong \mathbb{R}^{\varphi(m)}$ is the convex hull of the $m$-th roots of unity, introduced by Beck and Hoşten [BH06] in their study of cyclotomic lattice growth series. A companion paper [Per26] proved that $C_m$ is not normal for every odd $m$ with at least three distinct prime factors satisfying $3 \mid m$ or $385 \mid m$, and conjectured that non-normality holds for every odd $m$ with at least three distinct prime factors. Here we prove that conjecture in full by a uniform closed-form algebraic construction (discovered computationally from small prime-triple witnesses, after which the proof and verification require no computer search). For any triple of distinct primes $5 \le p < q < r$, we order $(p, q, r)$ into $(P, Q, R)$ by block density $\rho(n) = \lfloor n/5 \rfloor / n \in [1/7, 1/5]$ and construct an explicit $Z_2 \times Z_2$-symmetric $5 \times 5 \times 5$ block relation $A \in \{-2, -1, 0, 1, 2\}^{P \times Q \times R}$ together with a closed-form 13-entry rational face functional $y = 1 - X$. We prove algebraically that the relations supported on $S = \mathrm{supp}(A)$ form a line spanned by $A$, that all line sums of $y$ vanish identically, and that all 13 entries of $X$ are strictly positive on the entire simplex $1/7 \le a \le b \le g \le 1/5$ via exact integer Bernstein barycentric expansions whose every coefficient is positive. Combining this uniform $p \ge 5$ theorem with the $3 \mid m$ theorem and tensor-lifting lemma of [Per26] proves that $C_m$ is not normal for every odd integer $m$ with at least three distinct prime factors. Fourteen core algebraic theorems (the prime density band, barycentric bijection, Bernstein positivity of all 13 entries, all 16 orbit line-sum identities, and the 4-block cancellation step `four_block_uniqueness` of Lemma 2) are machine-checked in Lean 4 (`v4.36.0`, zero external dependencies, zero `sorry`, standard axioms only), while the full bipartite-graph connectivity and potential-propagation argument of Lemma 2 and the box-model reductions of [Per26] are proved on paper; the generated faces are also verified in exact zero-float $\mathbb{Q}(\zeta_m)$ arithmetic across eight prime triples from $C_{385}$ to $C_{4199} = C_{13 \cdot 17 \cdot 19}$ ($\varphi(4199) = 3456$). Version 1.1 corrects four statements of version 1.0.1; see the Version history.

**Keywords.** Cyclotomic polytopes; Integer decomposition property; Normal polytopes; Roots of unity; Bernstein positivity; Lean 4.

*Version 1.1, 2026-12-19. This work is licensed under CC BY 4.0. Archived at https://doi.org/10.5281/zenodo.24962130.*

# Introduction {#sec.intro}

Let $\mu_m = \{1, \zeta_m, \dots, \zeta_m^{m-1}\}$ be the $m$-th roots of unity in the cyclotomic ring $L_m = \mathbb{Z}[\zeta_m]$, viewed as a lattice of rank $\varphi(m)$ inside $V_m = L_m \otimes_{\mathbb{Z}} \mathbb{R}$. The *cyclotomic polytope* is the lattice polytope $C_m = \mathrm{conv}(\mu_m)$. A lattice polytope $P$ is *normal* (has the integer decomposition property) if for every integer $h \ge 1$, every lattice point in the dilation $hP \cap L_m$ can be written as a sum of $h$ lattice points of $P \cap L_m$ [BG09].

Beck and Hoşten [BH06, Theorem 7, Lemma 11, and Theorem 13] proved that $C_m$ is normal whenever $m$ has at most two distinct odd prime factors (that is, $m = 2^a$, $p^b$, $2^a p^b$, $p^b q^c$, or $2^a p^b q^c$ for distinct odd primes $p, q$), because $C_m$ then decomposes as a free sum of copies of $C_{\mathrm{rad}(m)}$ whose vertex matrix is totally unimodular. When $m$ has at least three distinct odd prime factors, total unimodularity fails [BH06, Section 3], and Beck and Hoşten flagged $m = 105 = 3 \cdot 5 \cdot 7$ as the first open case (noting a remark of Sullivant linking normality of $C_{105}$ to Parker's Conjecture 1). Our companion paper [Per26] gave the first proof of non-normality for $C_{105}$ and extended it via two-axis extender tables (Lemma XX) and tensor lifting (Lemma T) to every odd $m$ with at least three distinct prime factors such that $3 \mid m$ or $385 \mid m$.

That paper left open all odd $m$ with at least three distinct prime factors whose smallest prime is at least $5$ and which are not divisible by $385$, starting at $m = 455 = 5 \cdot 7 \cdot 13$ and $m = 1001 = 7 \cdot 11 \cdot 13$, and conjectured that every odd $m$ with at least three distinct prime factors fails to be normal.

In this paper we settle the entire odd case completely and unconditionally, replacing computer-searched extender tables with a single uniform closed-form algebraic family (discovered computationally from small prime-triple examples, while its proof and verification are purely algebraic and require no search):

**Theorem 1 (Full odd Beck-Hoşten theorem).** *For every odd integer $m$ with at least three distinct prime factors, the cyclotomic polytope $C_m$ is not normal.*

By the $3 \mid m$ theorem and Lemma T of [Per26], Theorem 1 reduces immediately to proving that for every triple of distinct primes $5 \le p < q < r$, the $p \times q \times r$ box model of $C_{pqr}$ carries a Lemma E face. We establish this directly as Theorem 2 below, with explicit closed-form formulas for the relation $A$, the face functional $y = 1 - X$, the tight support size $|S|$, and the witness degree $h$ of the non-decomposable lattice point $\alpha \in h C_{pqr} \cap L_{pqr}$.

# Setup: the box model, Lemma E, and Lemma T {#sec.setup}

We briefly recall the exact framework established in [Per26, Sections 2 and 4]. Let $m = PQR$ be a product of three distinct odd primes. By the Chinese remainder theorem,
$$
\mathbb{Q}(\zeta_{PQR}) \cong \mathbb{Q}(\zeta_P) \otimes_{\mathbb{Q}} \mathbb{Q}(\zeta_Q) \otimes_{\mathbb{Q}} \mathbb{Q}(\zeta_R),
$$
and the $m$-th roots of unity are indexed by the 3D box $[P] \times [Q] \times [R]$ via $(i_1, i_2, i_3) \mapsto \zeta_m^{(m/P) i_1 + (m/Q) i_2 + (m/R) i_3}$. Because the only linear relation among $\mu_p$ for prime $p$ is $\sum_{\omega \in \mu_p} \omega = 0$:

1. A $\mathbb{Q}$-linear functional on $V_m$ is uniquely represented by a table $y \in \mathbb{Q}^{P \times Q \times R}$ whose every axis-parallel line sums to zero (fixing any two coordinates and summing over the third gives $0$).
2. A table $a \in \mathbb{Q}^{P \times Q \times R}$ satisfies $\sum a(i_1, i_2, i_3)\,\zeta_m^{(m/P)i_1 + (m/Q)i_2 + (m/R)i_3} = 0$ if and only if $a$ is orthogonal to every zero-line-sum table, if and only if $a$ lies in the span of the 1-, 2-, and 3-line indicators, if and only if all axis-1 slices $a[i_1] \in \mathbb{Q}^{Q \times R}$ lie in the same equivalence class modulo 2D row-plus-column potentials $a[i_1](j, l) - a[0](j, l) = \rho_{i_1}(j) + \gamma_{i_1}(l)$.

A *Lemma E face* of the box $[P] \times [Q] \times [R]$ is a triple $(y, S, a)$ where $y \in \mathbb{Q}^{P \times Q \times R}$ has all line sums zero and $y \le 1$, $S = \{c : y(c) = 1\}$ is the tight set, the box relations supported on $S$ form a one-dimensional line spanned by a primitive integer table $a$ ($\gcd(a) = 1$), and some integer $d \ge 2$ divides both a positive entry and a negative entry of $a$.

By Corollary 9 of [BH06], the only lattice points of $C_m$ are the roots $\mu_m$ and the interior origin $0$, so every nonempty proper face $F = \mathrm{conv}(S)$ satisfies hypothesis (H1) of [Per26, Lemma E]. Hence any Lemma E face of the box $[P] \times [Q] \times [R]$ yields a positive integer $h = \sum_{w \in S} (a_w \bmod d)/d$ and an explicit lattice point $\alpha = \sum_{w \in S} \frac{a_w \bmod d}{d}\, w \in h F \cap L_m$ that is not a sum of $h$ lattice points of $F$, proving $C_{PQR}$ is not normal. Finally, by [Per26, Lemma T], if $m$ is odd, $p$ is the smallest prime factor of $m$, $q, r$ are two other prime factors of $m$, and the box $p \times q \times r$ has a Lemma E face, then $C_m$ is not normal.

# The uniform $Z_2 \times Z_2$ block construction {#sec.construction}

We now construct a uniform Lemma E face for every triple of distinct primes $5 \le p < q < r$.

## Ratio ordering into the simplex $[1/7, 1/5]$ {#sec.ordering}

For any integer $n \ge 5$, define the block count $m(n) := \lfloor n/5 \rfloor$ and the block density $\rho(n) := m(n)/n$.

**Lemma 1 (Prime density band).** *For every integer $n \ge 5$ with $n \notin \{8, 9\}$ (in particular, for every prime $n \ge 5$), we have $m(n) \ge 1$, $4 m(n) < n$, and $\frac{1}{7} \le \rho(n) \le \frac{1}{5}$.*

*Proof.* For $n \in \{5, 6, 7, 10, 11, 12, 13\}$, direct evaluation gives $m(n) \in \{1, 2\}$, $4 m(n) < n$, and $\rho(n) \in \{1/5, 1/6, 1/7, 2/10, 2/11, 2/12, 2/13\} \subset [1/7, 1/5]$ (since $2/13 = 14/91 > 13/91 = 1/7$). For $n \ge 14$, write $n = 5 q + r$ with $0 \le r \le 4$; then $m(n) = q \ge (n - 4)/5$, so $\rho(n) \ge \frac{1}{5} - \frac{4}{5n} \ge \frac{1}{5} - \frac{4}{70} = \frac{1}{7}$, while $m(n) \le n/5$ gives $4 m(n) \le 4n/5 < n$ and $\rho(n) \le 1/5$. $\square$

Given any three distinct primes $5 \le p < q < r$, permute them into $(P, Q, R)$ in nondecreasing order of $\rho$:
$$
\frac{1}{7} \le a := \frac{k}{P} \le b := \frac{j}{Q} \le g := \frac{m}{R} \le \frac{1}{5},
$$
where $k = \lfloor P/5 \rfloor$, $j = \lfloor Q/5 \rfloor$, $m = \lfloor R/5 \rfloor$. By Lemma 1, $k, j, m \ge 1$ and the tail block sizes $P - 4k$, $Q - 4j$, and $R - 4m$ are all at least $1$. Partition the three coordinate axes into five contiguous blocks each:

- Axis 1 ($[P]$): four active slice blocks $S_{00}, S_{01}, S_{10}, S_{11}$ of size $k$ each, and one background slice block $S_{\mathrm{bg}}$ of size $P - 4k \ge 1$.
- Axis 2 ($[Q]$): four row blocks $I_0, I_1, I_2, I_3$ of size $j$ each, and one tail row block $I_4$ of size $Q - 4j \ge 1$.
- Axis 3 ($[R]$): four column blocks $J_0, J_1, J_2, J_3$ of size $m$ each, and one tail column block $J_4$ of size $R - 4m \ge 1$.

## The relation table $A$ and its symmetries {#sec.relation}

Define the $Q \times R$ background block matrix $B_{j,m}$ to be $-1$ on $(I_0 \times J_0) \cup (I_1 \times J_1)$, $+1$ on $(I_2 \times J_2) \cup (I_3 \times J_3)$, and $0$ everywhere else. For each active slice index $(\alpha, \beta) \in \{0, 1\}^2$, define the row potential $r^{(\alpha,\beta)} \in \{-1, 0, 1\}^Q$ and column potential $c^{(\alpha,\beta)} \in \{-1, 0, 1\}^R$ by
$$
r^{(\alpha,\beta)}(u) = \begin{cases} +1 & u \in I_\alpha, \\ -1 & u \in I_{2+\beta}, \\ 0 & \text{otherwise,} \end{cases}
\qquad
c^{(\alpha,\beta)}(v) = \begin{cases} +1 & v \in J_{1-\alpha}, \\ -1 & v \in J_{2+(1-\beta)}, \\ 0 & \text{otherwise.} \end{cases}
$$
Define the integer table $A \in \{-2, -1, 0, 1, 2\}^{P \times Q \times R}$ slice-by-slice:
$$
A[i] := \begin{cases} B_{j,m} & \text{if } i \in S_{\mathrm{bg}}, \\ B_{j,m} + r^{(\alpha,\beta)} \otimes \mathbf{1}_R + \mathbf{1}_Q \otimes c^{(\alpha,\beta)} & \text{if } i \in S_{\alpha\beta}. \end{cases}
$$

![Collapsed 5x5 block slices of the uniform relation A and the 13 complement orbits of X.](figures/fig1_canonical_slices.pdf){width=85%}

Figure 1 displays the collapsed $5 \times 5$ block structure of the background slice $S_{\mathrm{bg}}$ and the active slice $S_{00}$. Three algebraic properties of $A$ are immediate from the definition:

1. **Box relation:** Every slice $A[i]$ differs from $B_{j,m}$ by a 2D row-plus-column potential, so $A$ has constant slice class $[B_{j,m}]$ and is a valid relation in $[P] \times [Q] \times [R]$.
2. **Primitivity and $d = 2$ on both signs:** On each active slice $S_{\alpha\beta}$, the potential $r^{(\alpha,\beta)} + c^{(\alpha,\beta)}$ cancels all four diagonal blocks of $B_{j,m}$ to $0$, produces $+2$ on $I_\alpha \times J_{1-\alpha}$ and $-2$ on $I_{2+\beta} \times J_{2+(1-\beta)}$, and takes values in $\{-1, 0, +1\}$ elsewhere. On $S_{\mathrm{bg}}$, $A$ takes values in $\{-1, 0, +1\}$. Thus $\gcd(A) = 1$ and $d = 2$ divides both a positive entry ($+2$) and a negative entry ($-2$).
3. **Exact support size and witness degree:** Counting the nonzero blocks and odd blocks directly yields
$$
|S| = 4(P - 4k)jm + 8k(jR + mQ - 5jm), \qquad h = 2(P - 4k)jm + 4k(jR + mQ - 6jm),
$$
and $\sum A = 0$ identically since $\sum B_{j,m} = (-1 - 1 + 1 + 1)jm = 0$ and $\sum r^{(\alpha,\beta)} = \sum c^{(\alpha,\beta)} = 0$.

# Exact uniqueness of the relation on $S$ {#sec.uniqueness}

Let $S := \mathrm{supp}(A) = \{(i, u, v) \in [P] \times [Q] \times [R] : A(i, u, v) \ne 0\}$, and for each slice $i \in [P]$ let $S(i) := \{(u, v) : (i, u, v) \in S\}$.

**Lemma 2 (Rank uniqueness).** *For all integers $k, j, m \ge 1$ with $4k < P$, $4j < Q$, and $4m < R$, every box relation $b \in \mathbb{Q}^{P \times Q \times R}$ supported on $S$ is a scalar multiple of $A$. In particular, $\mathrm{rank}(S) = |S| - 1$.*

*Proof.* First, we show that for every slice $i \in [P]$, the bipartite graph $G_i$ on vertex sets $[Q] \sqcup [R]$ with edge set $([Q] \times [R]) \setminus S(i)$ is connected, which implies that no nonzero 2D row-plus-column potential can be supported on $S(i)$:

- For $i \in S_{\mathrm{bg}}$, the tail row block $I_4$ is nonempty and every $u \in I_4$ is adjacent in $G_i$ to every column $v \in [R]$; likewise the tail column block $J_4$ is nonempty and every $v \in J_4$ is adjacent to every row $u \in [Q]$. Hence $G_i$ is connected of diameter at most $3$.
- For $i \in S_{\alpha\beta}$, every $u \in I_4$ is adjacent in $G_i$ to $J_4 \cup J_\alpha \cup J_{2+\beta}$, and every $v \in J_4$ is adjacent to $I_4 \cup I_{1-\alpha} \cup I_{2+1-\beta}$. Because $r^{(\alpha,\beta)} + c^{(\alpha,\beta)}$ cancels all four diagonal blocks of $B_{j,m}$, the blocks $I_\alpha \times J_\alpha$, $I_{2+\beta} \times J_{2+\beta}$, $I_{1-\alpha} \times J_{1-\alpha}$, and $I_{2+1-\beta} \times J_{2+1-\beta}$ all lie inside $S(i)^c$. These edges attach $I_\alpha$ to $J_\alpha$, $I_{2+\beta}$ to $J_{2+\beta}$, $J_{1-\alpha}$ to $I_{1-\alpha}$, and $J_{2+1-\beta}$ to $I_{2+1-\beta}$, so every vertex of $G_i$ connects to $I_4 \cup J_4$ in at most $3$ hops.

Now let $b$ be any box relation supported on $S$, and fix $i_0 \in S_{\mathrm{bg}}$. Then $b[i_0]$ vanishes outside $\bigcup_{t=0}^3 (I_t \times J_t)$. For any active slice $i \in S_{\alpha\beta}$, there exist potentials $\rho \in \mathbb{Q}^Q$ and $\gamma \in \mathbb{Q}^R$ such that $b[i](u, v) = b[i_0](u, v) + \rho(u) + \gamma(v)$ vanishes for all $(u, v) \notin S(i)$.

1. On $I_4 \times J_4 \subset S(i)^c$, $b[i_0] = 0$, so $\rho(u) + \gamma(v) = 0$; shifting $(\rho, \gamma)$ by a constant $(+c, -c)$ normalizes $\rho|_{I_4} = 0$ and $\gamma|_{J_4} = 0$.
2. On $(I_{1-\alpha} \cup I_{2+1-\beta}) \times J_4 \subset S(i)^c$, $b[i_0] = 0$ and $\gamma|_{J_4} = 0$, giving $\rho = 0$ on $I_{1-\alpha} \cup I_{2+1-\beta}$.
3. On $I_4 \times (J_\alpha \cup J_{2+\beta}) \subset S(i)^c$, $b[i_0] = 0$ and $\rho|_{I_4} = 0$, giving $\gamma = 0$ on $J_\alpha \cup J_{2+\beta}$.
4. On $I_\alpha \times J_{2+1-\beta}$, we have $B_{j,m} = 0$ and $r^{(\alpha,\beta)} + c^{(\alpha,\beta)} = 1 - 1 = 0$, so $I_\alpha \times J_{2+1-\beta} \subset S(i)^c$. Since $j, m \ge 1$, $\rho(u) + \gamma(v) = 0$ on $I_\alpha \times J_{2+1-\beta}$ forces $\rho$ to take a constant value $\rho_\alpha$ on $I_\alpha$ and $\gamma$ to take the constant value $-\rho_\alpha$ on $J_{2+1-\beta}$.
5. Symmetrically, $I_{2+\beta} \times J_{1-\alpha} \subset S(i)^c$ forces $\rho$ to take a constant value $\rho_{2+\beta}$ on $I_{2+\beta}$ and $\gamma$ to take the constant value $-\rho_{2+\beta}$ on $J_{1-\alpha}$.
6. Vanishing of $b[i] = b[i_0] + \rho + \gamma$ on the four cancelled diagonal blocks forces $b[i_0]$ to be constant on each block $I_t \times J_t$, with block values $b_0, b_1, b_2, b_3$ satisfying
$$
b_\alpha = -\rho_\alpha = +\gamma|_{J_{2+1-\beta}} = -b_{2+1-\beta}, \qquad b_{1-\alpha} = -\gamma|_{J_{1-\alpha}} = +\rho_{2+\beta} = -b_{2+\beta}.
$$

Evaluating these two identities on a slice in $S_{00}$ gives $b_0 = -b_3$ and $b_1 = -b_2$. Evaluating them on a slice in $S_{01}$ gives $b_0 = -b_2$ and $b_1 = -b_3$. Together these force $b_0 = b_1 = -b_2 = -b_3 = -t$ for a single scalar $t \in \mathbb{Q}$, i.e., $b[i_0] = t B_{j,m} = t A[i_0]$. Finally, for every slice $i \in [P]$, the difference $b[i] - t A[i]$ is a 2D potential supported on $S(i)$; because $G_i$ is connected, $b[i] - t A[i] = 0$. Hence $b = t A$. $\square$

# Closed-form face functional and Bernstein positivity {#sec.positivity}

To prove that $S = \mathrm{supp}(A)$ is the tight set of a face of $[P] \times [Q] \times [R]$, we construct an explicit rational table $X \in \mathbb{Q}^{P \times Q \times R}$ such that $X = 0$ on $S$, $X > 0$ strictly everywhere on $S^c$, and the line sums of $X$ along axes $1$, $2$, and $3$ equal $P$, $Q$, and $R$, respectively. Then $y := 1 - X$ has all line sums zero, satisfies $y \le 1$, and attains $y = 1$ precisely on $S$.

Because both $A$ and the block weights are invariant under the $Z_2 \times Z_2$ swaps $(I_0 \leftrightarrow I_1, J_0 \leftrightarrow J_1)$ and $(I_2 \leftrightarrow I_3, J_2 \leftrightarrow J_3)$ as well as the sign-reversing duality $(I_0, I_1, J_0, J_1) \leftrightarrow (I_2, I_3, J_2, J_3)$, the $81$ complement blocks of the $5 \times 5 \times 5$ block quotient partition into exactly $13$ orbits: five on $S_{\mathrm{bg}}$ ($u, v, p, q, z$) and eight on each active slice $S_{\alpha\beta}$ ($d_1, d_2, e_1, e_2, f_1, p_0, q_0, z_0$), as labelled in Figure 1.

Explicitly, on $S_{\mathrm{bg}}$ we assign $u$ to $(I_0 \times J_1) \cup (I_1 \times J_0) \cup (I_2 \times J_3) \cup (I_3 \times J_2)$, $v$ to $((I_0 \cup I_1) \times (J_2 \cup J_3)) \cup ((I_2 \cup I_3) \times (J_0 \cup J_1))$, $p$ to $(I_0 \cup \dots \cup I_3) \times J_4$, $q$ to $I_4 \times (J_0 \cup \dots \cup J_3)$, and $z$ to $I_4 \times J_4$. On each active slice $S_{\alpha\beta}$ we assign $d_1$ to $(I_\alpha \times J_\alpha) \cup (I_{2+\beta} \times J_{2+\beta})$, $d_2$ to $(I_{1-\alpha} \times J_{1-\alpha}) \cup (I_{2+1-\beta} \times J_{2+1-\beta})$, $e_1$ to $(I_\alpha \times J_{2+1-\beta}) \cup (I_{2+\beta} \times J_{1-\alpha})$, $e_2$ to $(I_{1-\alpha} \times J_{2+\beta}) \cup (I_{2+1-\beta} \times J_\alpha)$, $f_1$ to $(I_{1-\alpha} \times J_\alpha) \cup (I_{2+1-\beta} \times J_{2+\beta})$, $p_0$ to $(I_{1-\alpha} \cup I_{2+1-\beta}) \times J_4$, $q_0$ to $I_4 \times (J_\alpha \cup J_{2+\beta})$, and $z_0$ to $I_4 \times J_4$.

Fixing the two free orbit parameters to $z = 1/3$ and $f_1 = 3/4$ yields the unique closed-form rational solution of the 16 orbit line-sum equations:
$$
\begin{aligned}
d_1 &= \frac{2ab - 2ag + bg}{4abg}, &
d_2 &= \frac{bg + 2ag - 2ab}{4abg}, &
e_1 &= \frac{2ab + 2ag - bg}{4abg}, \\
p &= \frac{2b + 1}{6b}, &
q &= \frac{2g + 1}{6g}, &
z_0 &= \frac{2a + 1}{6a}, \\
p_0 &= \frac{8ab + 4a + 4b - 1}{12ab}, &
q_0 &= \frac{8ag + 4a + 4g - 1}{12ag}, &
u &= \frac{2 - 3a}{2(1 - 4a)},
\end{aligned}
$$
together with $z = \frac{1}{3}$, $f_1 = \frac{3}{4}$, and the two cubic-numerator entries
$$
\begin{aligned}
e_2 &= \frac{23abg + 10ab + 10ag - 4a + 13bg - 4b - 4g + 1}{12abg}, \\
v &= \frac{-23abg - 16ab - 16ag + 4a + 2bg + 4b + 4g - 1}{12bg(1 - 4a)}.
\end{aligned}
$$

**Lemma 3 (Exact line sums and strict positivity).** *For all $(a, b, g)$ satisfying $\frac{1}{7} \le a \le b \le g \le \frac{1}{5}$:*

1. *All 1-line sums of $X$ equal $P$, all 2-line sums equal $Q$, and all 3-line sums equal $R$.*
2. *Every one of the 13 entries of $X$ is strictly positive (in fact $\ge 1/6$).*

*Proof.* For (1), dividing the axis-1, axis-2, and axis-3 line sums by $P$, $Q$, and $R$ respectively expresses them in terms of the normalized weights $(a, a, a, a, 1-4a)$, $(b, b, b, b, 1-4b)$, and $(g, g, g, g, 1-4g)$. By $Z_2 \times Z_2$ and $A \leftrightarrow B$ symmetry, the $75$ block line-sum equations reduce to $16$ orbit equations, each of which is an exact polynomial identity upon clearing the common denominator $12 a b g (1 - 4a)$ (checked for all $16$ orbit identities in Lean 4 and all $75$ block lines symbolically).

For (2), parameterize the simplex $\frac{1}{7} \le a \le b \le g \le \frac{1}{5}$ in exact barycentric coordinates with nonnegative weights $t_1, t_2, t_3, t_4 \ge 0$ and $S = t_1 + t_2 + t_3 + t_4 > 0$:
$$
a = \frac{5(t_1 + t_2 + t_3) + 7 t_4}{35 S}, \qquad
b = \frac{5(t_1 + t_2) + 7(t_3 + t_4)}{35 S}, \qquad
g = \frac{5 t_1 + 7(t_2 + t_3 + t_4)}{35 S}.
$$
This map is an exact integer bijection on rational triples $(k/P, j/Q, m/R)$ with $1/7 \le k/P \le j/Q \le m/R \le 1/5$, realized explicitly by $t_4 = (35k - 5P)QR$, $t_3 = 35(jP - kQ)R$, $t_2 = 35(mQ - jR)P$, $t_1 = (7R - 35m)PQ$, and $S = 2PQR > 0$.

Every denominator factor $a, b, g, 1 - 4a$ is manifestly positive on $[1/7, 1/5]$. Substituting $(a, b, g)$ into each of the 11 non-constant numerators and clearing powers of $35 S$ yields a homogeneous integer polynomial in $(t_1, t_2, t_3, t_4)$ of degree $1$, $2$, or $3$ whose *every single coefficient is strictly positive*:

- Linear numerators ($p, q, u, z_0$): minimum barycentric coefficients $45, 45, 49, 45$.
- Quadratic numerators ($d_1, d_2, e_1, p_0, q_0$): minimum barycentric coefficients $15, 25, 75, 375, 375$.
- Cubic numerators ($e_2, v$): minimum barycentric coefficients $525$ (20 terms, all positive) and $686$ (20 terms, all positive).

Since $t_1, t_2, t_3, t_4 \ge 0$ and at least one $t_r > 0$, the diagonal power sum $t_1^d + t_2^d + t_3^d + t_4^d > 0$, so every numerator is strictly positive throughout the simplex. $\square$

![Prime block densities rho(p) in [1/7, 1/5] and minimum face entry X across the simplex.](figures/fig2_bernstein_simplex.pdf){width=96%}

Figure 2 illustrates both halves of the argument: panel (a) displays $\rho(p) = \lfloor p/5 \rfloor / p$ for all primes $5 \le p \le 101$ landing inside the band $[1/7, 1/5]$, and panel (b) tracks $\min_{1 \le r \le 13} X_r(a, b, g)$ along three extremal rays of the simplex, showing that the global minimum stays well above zero at $1/6$ (attained by $v = 1/6$ at $(1/5, 1/5, 1/5)$).

# Proof of the main theorems {#sec.proof}

**Theorem 2 (Uniform Lemma E face for all prime triples $5 \le p < q < r$).** *For every triple of distinct primes $5 \le p < q < r$, the box $[p] \times [q] \times [r]$ carries an explicit Lemma E face $(y, S, A)$ with $d = 2$ and $A \in \{-2, -1, 0, 1, 2\}^{p \times q \times r}$.*

*Proof.* By Lemma 1, $\rho(p), \rho(q), \rho(r) \in [1/7, 1/5]$ and $4 m(n) < n$ for each prime $n \in \{p, q, r\}$. Reordering $(p, q, r)$ to $(P, Q, R)$ so that $\rho(P) \le \rho(Q) \le \rho(R)$ places $(a, b, g)$ inside the simplex $1/7 \le a \le b \le g \le 1/5$. Define $(A, X)$ as in Sections 3 and 5, and put $y := 1 - X$. By Lemma 3, $y$ has all line sums zero, satisfies $y \le 1$, and has tight set $\{y = 1\} = \{X = 0\} = \mathrm{supp}(A) = S$. By Section 3, $A$ is a primitive box relation with $d = 2$ dividing $+2$ and $-2$. By Lemma 2, the relations supported on $S$ form the one-dimensional line $\mathbb{Q} A$. Permuting the three axes back to $(p, q, r)$ gives a Lemma E face of $[p] \times [q] \times [r]$. $\square$

*Proof of Theorem 1.* Let $m$ be any odd integer with at least three distinct prime factors, and let $p < q < r$ be three distinct prime factors of $m$ with $p$ the smallest prime factor of $m$.

- If $p = 3$, then $3 \mid m$, and $C_m$ is not normal by [Per26, Theorem 1].
- If $p \ge 5$, then $5 \le p < q < r$, so the box $[p] \times [q] \times [r]$ carries a Lemma E face by Theorem 2. Because $p$ is the smallest prime factor of $m$, [Per26, Lemma T] implies that $C_m$ is not normal. $\square$

# Exact zero-float $\mathbb{Q}(\zeta_m)$ checks {#sec.checks}

Although the proof of Theorems 1 and 2 is purely algebraic and its verification requires no computer search (computation was used only to discover the uniform $5 \times 5 \times 5$ block template from small examples), we independently tested the explicit certificates generated by `code/verify_universal.py` against the exact zero-float cyclotomic-field verifier of [Per26] across eight prime triples spanning smallest primes $p \in \{5, 7, 11, 13\}$. For each triple, the verifier constructs $\Phi_m(x)$ by exact polynomial division, extends $y$ to a $\mathbb{Q}$-linear functional on the power basis of $\mathbb{Q}(\zeta_m)$, checks $y \le 1$ on all $m$ roots with equality exactly on $S$, computes the exact rational rank $\mathrm{rank}(S) = |S| - 1$, confirms $\gcd(A) = 1$ with $d = 2$ dividing both signs, and verifies integrality of the non-decomposable point $\alpha \in h C_m \cap L_m$.

![Zero-float Q(zeta_m) verification ladder from C_385 to C_4199.](figures/fig3_verification_ladder.pdf){width=94%}

Figure 3 summarizes the scaling of $\varphi(m)$, the tight support $|S|$, and the witness degree $h$ across all eight verified prime triples, confirming that the closed-form support and degree formulas of Section 3 match every exact run with zero discrepancy.

Because the verifier works entirely over $\mathbb{Q}$ using exact polynomial reduction modulo $\Phi_m(x)$ and exact rational rank computation, each pass provides an independent check of the algebraic identities in Sections 3 through 5. Across all eight verified prime triples, the minimum functional value $y_{\min}$ remains bounded in $[-3.375, -2.500]$ and the exact rational rank equals $|S| - 1$ in every dimension up to $\varphi(4199) = 3456$. Table 1 collects the exact invariants and runtimes for each triple.

| $m$ | Primes | Box $P \times Q \times R$ | $\varphi(m)$ | $|S|$ | $h$ | $y_{\min}$ | Exact check |
|---:|---|---|---:|---:|---:|---:|---|
| 385 | $5 \cdot 7 \cdot 11$ | $7 \times 11 \times 5$ | 240 | 112 | 48 | $-2.500$ | PASS (0.25 s) |
| 455 | $5 \cdot 7 \cdot 13$ | $7 \times 13 \times 5$ | 288 | 128 | 56 | $-3.000$ | PASS (0.39 s) |
| 715 | $5 \cdot 11 \cdot 13$ | $13 \times 11 \times 5$ | 480 | 216 | 92 | $-2.625$ | PASS (1.39 s) |
| 1001 | $7 \cdot 11 \cdot 13$ | $7 \times 13 \times 11$ | 720 | 272 | 120 | $-3.250$ | PASS (2.70 s) |
| 1105 | $5 \cdot 13 \cdot 17$ | $13 \times 17 \times 5$ | 768 | 332 | 142 | $-2.708$ | PASS (3.74 s) |
| 1309 | $7 \cdot 11 \cdot 17$ | $7 \times 17 \times 11$ | 960 | 368 | 160 | $-2.833$ | PASS (7.91 s) |
| 2431 | $11 \cdot 13 \cdot 17$ | $13 \times 17 \times 11$ | 1920 | 712 | 308 | $-2.958$ | PASS (58.77 s) |
| 4199 | $13 \cdot 17 \cdot 19$ | $13 \times 19 \times 17$ | 3456 | 1188 | 522 | $-3.375$ | PASS (212.44 s) |

*Table 1. Zero-float exact verification of the uniform closed-form Lemma E faces ($d = 2$) across eight prime triples from $C_{385}$ to $C_{4199}$. Machine-readable summary archived in `code/universal_verification_results.json`.*

# Lean 4 machine-checked algebraic core {#sec.lean}

The directory `lean/` contains a self-contained Lean 4 (`v4.36.0`, zero external dependencies) formalization in `lean/FullOddBeckHosten/Core.lean`, configured by `lean/lakefile.toml` and `lean/lean-toolchain` and audited by `lean/AxiomCheck.lean`. Fourteen theorems compile cleanly via `lake build && lake env lean AxiomCheck.lean` with zero `sorry` and depend only on the standard axioms `[propext, Classical.choice, Quot.sound]`:

- `rho_range_for_all_primes_ge_5`: Lemma 1 ($1 \le \lfloor n/5 \rfloor$, $4\lfloor n/5 \rfloor < n$, and $1/7 \le \lfloor n/5 \rfloor / n \le 1/5$ for all $n \ge 5, n \notin \{8, 9\}$).
- `barycentric_bijection`: exact integer linear bijection between $1/7 \le k/P \le j/Q \le m/R \le 1/5$ and nonnegative barycentric weights $(t_1, t_2, t_3, t_4)$ summing to $2PQR > 0$.
- `all_denominators_pos`, `d1_num_pos`, `d2_num_pos`, `e1_num_pos`, `e2_num_pos`, `v_num_pos`, `p0_num_pos`, `q0_num_pos`, `linear_nums_pos`: strict positivity of all denominators and all 11 non-constant numerators via exact positive-coefficient Bernstein sums (Lemma 3(2)).
- `all_16_line_sum_identities`: exact cleared-denominator polynomial verification of all 16 orbit line-sum equations (Lemma 3(1)).
- `four_block_uniqueness` and `relation_sum_zero_and_d2`: the core 4-block cancellation step of Lemma 2 plus $\sum A = 0$, $\gcd(1, 2) = 1$, and $2 \mid \pm 2$.

The full bipartite-graph connectivity and potential-propagation argument of Lemma 2 (reducing an arbitrary box relation supported on $S$ to the 4-block system) and the cyclotomic box-model reductions from [Per26] are proved in the text above rather than formalized in Lean.

# The even case and remaining open frontier {#sec.even}

Combined with Beck and Hoşten's theorem establishing normality whenever $m$ has at most two distinct odd prime factors [BH06, Theorem 7, Lemma 11, and Theorem 13] (which in particular covers every odd $m = p^a$ and $m = p^a q^b$), Theorem 1 completely characterizes normality for all odd integers $m \ge 1$: an odd cyclotomic polytope $C_m$ is normal if and only if $m$ has at most two distinct prime factors.

The sole remaining open regime after this paper is even $m$ with at least three distinct odd prime factors (starting at $m = 210 = 2 \cdot 3 \cdot 5 \cdot 7$). When $m$ is even, $-1 \in \mu_m$ makes $C_m$ centrally symmetric ($C_m = -C_m$). Consequently every functional $y$ with $\max y = 1$ automatically satisfies $y \ge -1$, and the one-sided faces used here (which attain $y_{\min} \in [-3.375, -2.5]$) do not directly transfer to even $m$.

# Reproducibility and archive contents {#sec.repro}

The archive contains `paper.md`, the companion introduction `intro/intro.md`, the Lean 4 project (`lean/FullOddBeckHosten/Core.lean`, `lean/FullOddBeckHosten.lean`, `lean/AxiomCheck.lean`, `lean/lakefile.toml`, `lean/lean-toolchain`), the exact generator/verifier `code/verify_universal.py` and verification output `code/universal_verification_results.json`, and the figure scripts `make_figures.py` and `figures/make_figures.py` with their outputs in `figures/` and `intro/figures/`.

# Acknowledgements {#sec.ack .unnumbered}

We are grateful to Matthias Beck and Serkan Hoşten, whose study of cyclotomic polytopes in *Cyclotomic polytopes and growth series of cyclotomic lattices*, Mathematical Research Letters [BH06], is the starting point of this work.

# Use of AI {#sec.ai .unnumbered}

Claude (Anthropic) and Gemini (Google) were used in December 2026, under the author's direction, for exploratory computation, derivations, code, checks, literature search, editing, typesetting and drafting.

# References {#sec.refs .unnumbered}

- [BG09] W. Bruns and J. Gubeladze, *Polytopes, Rings, and K-Theory*, Springer Monographs in Mathematics, Springer, New York, 2009. https://doi.org/10.1007/b105283
- [BH06] M. Beck and S. Hoşten, "Cyclotomic polytopes and growth series of cyclotomic lattices", *Math. Res. Lett.* 13 (2006), no. 4, 607 to 622. https://doi.org/10.48550/arXiv.math/0508136
- [dMU21] L. de Moura and S. Ullrich, "The Lean 4 theorem prover and programming language", in: *Automated Deduction (CADE 28)*, LNCS 12699, Springer, 2021, 625 to 635. https://doi.org/10.1007/978-3-030-79876-5_37
- [Per26] M. Perreault, *Non-normal cyclotomic polytopes for odd m with at least three distinct primes and 3 | m or 385 | m*, Zenodo, 2026. https://doi.org/10.5281/zenodo.24940663

# Version history {#sec.version-history .unnumbered}

**Version 1.1 (19 December 2026).** Corrects four statements of version 1.0.1 without changing any theorem, formula, proof, Lean file, or verified witness: (1) corrects the Introduction to state accurately that Beck and Hoşten [BH06] proved normality for every $m$ with at most two distinct odd prime factors (not only prime powers and $2p^a$); (2) removes the contradictory listing of odd $m = p^a q^b$ as an open frontier in Section 9 and the companion introduction, since Beck and Hoşten already established normality for at most two distinct odd prime factors, leaving only even $m$ with at least three distinct odd prime factors open after this paper; (3) clarifies that the uniform $5 \times 5 \times 5$ block template was discovered computationally from small examples while the proof and verification require no computer search; and (4) states the exact scope of the Lean 4 formalization plainly (polynomial identities, Bernstein positivity, and the `four_block_uniqueness` core step of Lemma 2, while the full graph-connectivity and potential-propagation argument of Lemma 2 is proved on paper). Also updates canonical page-1 front matter, removes an internal paper-number comment from `make_figures.py`, adds `figures/make_figures.py` beside the compiled figures, and formats reference DOIs as plain URLs.

**Version 1.0.1 (8 December 2026).** Added the Zenodo concept DOI to the manuscript and release metadata.

**Version 1.0 (8 December 2026).** Initial public release.
