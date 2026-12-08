# Non-normality of all odd cyclotomic polytopes with at least three distinct prime factors

Author: Michaël Perreault (Independent researcher, ORCID https://orcid.org/0009-0003-0017-7658)

Version 1.0.1, 2026-12-08.

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24962130.svg)](https://doi.org/10.5281/zenodo.24962130)

We prove that for every odd integer $m$ with at least three distinct prime factors, the cyclotomic polytope $C_m = \mathrm{conv}(\mu_m)$ is not normal, settling the odd half of the Beck and Hoşten (2006) normality problem with zero computer search. For any three distinct primes $5 \le p < q < r$, sorting by block density $\rho(n) = \lfloor n/5 \rfloor / n \in [1/7, 1/5]$ yields a uniform closed-form $Z_2 \times Z_2$-symmetric $5 \times 5 \times 5$ block Lemma E face $(A, y = 1 - X)$ with $d = 2$, proved strictly positive via positive-coefficient integer Bernstein barycentric expansions and unique in rank by an elementary algebraic argument. Combined with the $3 \mid m$ theorem and tensor-lifting lemma of our companion paper (doi:10.5281/zenodo.24940663), this settles every odd $m$ with at least three distinct prime factors. All 14 core algebraic theorems are machine-checked in Lean 4 (`v4.36.0`, zero external dependencies, zero `sorry`, standard axioms only), and exact zero-float $\mathbb{Q}(\zeta_m)$ checks pass on eight prime triples from $C_{385}$ to $C_{4199} = C_{13 \cdot 17 \cdot 19}$.

Source: [paper.md](paper.md). Text, figures, and verification records: CC BY 4.0 ([LICENSE-paper.md](LICENSE-paper.md)). Code in `lean/`, `code/`, and `make_figures.py`: MIT ([LICENSE](LICENSE)).

Archive contents: `paper.md` and `odd-cyclotomic-polytopes-non-normal.pdf`; `intro/` (companion introductory text `intro/intro.md`, `intro/settling-every-odd-cyclotomic-polytope-with-three-distinct-primes.pdf`, and `intro/figures/fig1_canonical_slices.pdf`); `figures/` (`figures/fig1_canonical_slices.pdf`, `figures/fig2_bernstein_simplex.pdf`, `figures/fig3_verification_ladder.pdf`); `make_figures.py`; `lean/` (`lean/FullOddBeckHosten/Core.lean`, `lean/FullOddBeckHosten.lean`, `lean/AxiomCheck.lean`, `lean/lakefile.toml`, `lean/lean-toolchain`); `code/` (`code/verify_universal.py`, `code/universal_verification_results.json`); `PROVENANCE.md`.

## Re-run

- Lean 4: `cd lean && lake build && lake env lean AxiomCheck.lean`
- Exact prime-triple verifier: `python3 code/verify_universal.py --include-2431`
- Figures: `python3 make_figures.py`

## Cite as

Perreault, M. Non-normality of all odd cyclotomic polytopes with at least three distinct prime factors, version 1.0.1. Zenodo. https://doi.org/10.5281/zenodo.24962130 (source: https://github.com/mik-tf/odd-cyclotomic-polytopes-non-normal). See [CITATION.cff](CITATION.cff).
