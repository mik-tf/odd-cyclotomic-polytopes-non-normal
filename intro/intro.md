---
title: 'Settling every odd cyclotomic polytope with three distinct primes `\\[1.2ex]\large\itshape`{=latex} An introduction to Non-normality of all odd cyclotomic polytopes with at least three distinct prime factors'
description: "An accessible introduction to our closed-form algebraic proof that the cyclotomic polytope C_m is not normal for every odd integer m with at least three distinct prime factors, completing the odd classification alongside Beck and Hosten (2006)."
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
header_title: "Settling every odd cyclotomic polytope with three distinct primes"
---

**Abstract.** This companion introduction to the research paper *Non-normality of all odd cyclotomic polytopes with at least three distinct prime factors* explains how a single $5 \times 5 \times 5$ block construction and 13 closed-form rational formulas prove that $C_m$ fails to be normal for every odd integer $m$ with at least three distinct prime factors.

**Keywords.** Cyclotomic polytopes; integer decomposition property; normal polytopes; roots of unity; Bernstein positivity.

*Version 1.1, 2026-12-19. This work is licensed under CC BY 4.0. Archived at https://doi.org/10.5281/zenodo.24962130.*

Take all $m$-th roots of unity on the unit circle inside the lattice $\mathbb{Z}[\zeta_m]$ ($\zeta_m = e^{2\pi i/m}$) and form their convex hull $C_m$, the *cyclotomic polytope* of Matthias Beck and Serkan Hoşten [BH06]. A lattice polytope is *normal* if every lattice point in $h C_m$ is a sum of $h$ lattice points in $C_m$. Beck and Hoşten [BH06] proved that $C_m$ is normal whenever $m$ has at most two distinct odd prime factors, leaving open integers with at least three distinct odd primes. Earlier [Per26], we showed $C_m$ is not normal for $m = 105$ and every odd $m$ divisible by $3$ or $385$ with at least three distinct primes. In the accompanying paper, we settle all remaining odd cases ($p \ge 5$) at once via a single closed-form algebraic construction (discovered computationally from small examples, after which proof and verification require no computer search).

# Why every prime $p \ge 5$ fits into one tiny grid {#sec.grid}

By the Chinese remainder theorem, when $m = PQR$ is a product of three distinct odd primes, the roots of unity form a three-dimensional box of size $P \times Q \times R$. A linear functional on the cyclotomic space is simply a 3D table of rational numbers whose entries sum to zero along every straight line parallel to any of the three axes. To prove $C_{PQR}$ is not normal, it suffices to exhibit a single face whose vertices obey only one linear relation $A$ (up to scaling), where the number $2$ divides both a positive entry and a negative entry of $A$.

The key observation is that every prime $n \ge 5$ can be sliced into four equal blocks of size $m(n) = \lfloor n/5 \rfloor$ plus one nonempty leftover tail of size $n - 4 m(n) \ge 1$. No matter how large $n$ grows, the fraction of the box occupied by each block, $\rho(n) = \lfloor n/5 \rfloor / n$, always lands inside the narrow interval $[1/7, 1/5]$. Ordering the three primes $(p, q, r)$ so that $1/7 \le a \le b \le g \le 1/5$ collapses every three-prime box in the universe onto the same $5 \times 5 \times 5$ block template.

![The two slice types of the universal 5x5x5 block construction.](figures/fig1_canonical_slices.pdf){width=96%}

Figure 1 shows the entire combinatorial heart of the proof. Most slices of the box carry the sparse background pattern $S_{\mathrm{bg}}$ (a block version of $\mathrm{diag}(-1, -1, +1, +1)$). Four equal groups of active slices add simple row-and-column potentials that cancel all four diagonal blocks to zero while creating $+2$ and $-2$ entries off the diagonal. That single cancellation simultaneously forces $A$ to be the unique relation on its support and opens enough zero cells in the complement to build a strictly positive slack table $X$.

# Thirteen rational formulas and a machine-checked proof {#sec.formulas}

Once the complement of the support is grouped by symmetry, the entire face functional $y = 1 - X$ collapses to just 13 explicit rational functions of the three block densities $(a, b, g)$. Setting two free constants to $z = 1/3$ and $f_1 = 3/4$ determines all 13 formulas uniquely. When rewritten in barycentric coordinates on the simplex $1/7 \le a \le b \le g \le 1/5$, every single numerator expands into a polynomial whose every coefficient is a strictly positive integer. That gives an elementary, unconditional proof that $X > 0$ everywhere off the face for every prime triple $5 \le p < q < r$.

We machine-checked 14 core algebraic theorems of this argument in Lean 4 (`v4.36.0`, zero external dependencies, zero `sorry`, standard axioms only) covering the prime density band, the barycentric bijection, Bernstein positivity of all 13 entries, all 16 orbit line-sum identities, and the 4-block cancellation step `four_block_uniqueness` of Lemma 2 (while the full graph-connectivity and potential-propagation argument of Lemma 2 is proved on paper). We also independently verified the resulting exact rational faces in $\mathbb{Q}(\zeta_m)$ across eight prime triples from $C_{385}$ all the way up to $C_{4199} = C_{13 \cdot 17 \cdot 19}$ (dimension $\varphi(4199) = 3456$). Combined with our earlier $3 \mid m$ theorem and tensor-lifting lemma [Per26], this proves that $C_m$ is not normal for every odd integer $m$ with at least three distinct prime factors.

# What stays open {#sec.open}

Because Beck and Hoşten [BH06] already proved that $C_m$ is normal whenever $m$ has at most two distinct odd prime factors (including every odd $m = p^a$ and $m = p^a q^b$), settling every odd integer with at least three distinct prime factors completes the classification for all odd $m \ge 1$. The sole remaining open regime after this paper is even integers $m$ with at least three distinct odd prime factors, starting at $m = 210 = 2 \cdot 3 \cdot 5 \cdot 7$, where central symmetry $C_m = -C_m$ prevents one-sided faces from reaching below $-1$ and requires new symmetric constructions.

# Acknowledgements {#sec.ack .unnumbered}

We are grateful to Matthias Beck and Serkan Hoşten, whose study of cyclotomic polytopes in *Cyclotomic polytopes and growth series of cyclotomic lattices* [BH06] is the starting point of this work.

# Use of AI {#sec.ai .unnumbered}

Claude (Anthropic) and Gemini (Google) were used in December 2026, under the author's direction, for drafting, figures and checks.

# Read the research paper {#sec.read .unnumbered}

This introductory text accompanies *Non-normality of all odd cyclotomic polytopes with at least three distinct prime factors*, by Michaël Perreault, archived at [doi:10.5281/zenodo.24962130](https://doi.org/10.5281/zenodo.24962130) and stored in the same repository (`paper.md`).

# References {#sec.refs .unnumbered}

- [BG09] W. Bruns and J. Gubeladze, *Polytopes, Rings, and K-Theory*, Springer Monographs in Mathematics, Springer, New York, 2009. https://doi.org/10.1007/b105283
- [BH06] M. Beck and S. Hoşten, "Cyclotomic polytopes and growth series of cyclotomic lattices", *Math. Res. Lett.* 13 (2006), no. 4, 607 to 622. https://doi.org/10.48550/arXiv.math/0508136
- [dMU21] L. de Moura and S. Ullrich, "The Lean 4 theorem prover and programming language", in: *Automated Deduction (CADE 28)*, LNCS 12699, Springer, 2021, 625 to 635. https://doi.org/10.1007/978-3-030-79876-5_37
- [Per26] M. Perreault, *Non-normal cyclotomic polytopes for odd m with at least three distinct primes and 3 | m or 385 | m*, Zenodo, 2026. https://doi.org/10.5281/zenodo.24940663
