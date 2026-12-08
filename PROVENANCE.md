# Provenance of "Non-normality of all odd cyclotomic polytopes with at least three distinct prime factors"

Author: Michaël Perreault (Independent researcher, ORCID https://orcid.org/0009-0003-0017-7658)
Date: 2026-12-07

## Timeline

| Date | Step |
|---|---|
| 2026-12-07 | Extension of cyclotomic polytope non-normality beyond `3 | m` and `385 | m`: exact zero-float Lemma E certificates at `C_455`, `C_715`, `C_1001`, `C_1309`, followed by a non-prime square `5 x 5 x 5` Lemma XX base proving all odd `m` divisible by `5`. |
| 2026-12-07 | Structural decomposition of the `5 x 5 x 5` base into the 4-nonzero canonical slice `diag(-1, -1, +1, +1)` and four `Z_2 x Z_2`-symmetric zero-sum potentials, yielding the uniform closed-form 13-entry rational face construction on `1/7 <= a <= b <= g <= 1/5` for every prime triple `5 <= p < q < r`. |
| 2026-12-07 | Machine-checked formalization of all 14 core algebraic theorems (prime ratio range, barycentric bijection, positive-coefficient Bernstein sums, all 16 line-sum identities, 4-block uniqueness, and `sum = 0`, `d = 2` parity) in Lean 4 `v4.36.0` (`lean/FullOddBeckHosten/Core.lean`, zero external dependencies, zero `sorry`, standard axioms only). |
| 2026-12-07 | Independent zero-float verification in exact `Q(zeta_m)` arithmetic across eight prime triples from `C_385` to `C_4199 = C_{13*17*19}` (`code/verify_universal.py`, `code/universal_verification_results.json`), symbolic audit of all 75/75 collapsed line sums, vector figures (`make_figures.py`), manuscript (`paper.md`), companion introduction (`intro/intro.md`), and clean PDF builds. |

## Verification Summary

- **Lean 4 (`lean/`):** Built with Lean 4 `v4.36.0` (zero external dependencies). `lake build && lake env lean AxiomCheck.lean` verified 14/14 theorems with zero `sorry` and standard axioms `propext`, `Classical.choice`, `Quot.sound` only.
- **Zero-float exact verification (`code/verify_universal.py`):** Passed 8/8 exact `Q(zeta_m)` checks on `C_385`, `C_455`, `C_715`, `C_1001`, `C_1105`, `C_1309`, `C_2431`, and `C_4199` (`phi = 3456`, `|S| = 1188`, `h = 522`, `d = 2`).

## SHA-256 Checksums

| Artifact | SHA-256 |
|---|---|
| `paper.md` | `55126be579d8f33d2c8def6f0275c989a5192ac21b30b7cc7a496376bef6efa4` |
| `intro/intro.md` | `7e2f12be9aed95d1d916fe0da8c816ec8576c6a5265463ffd3ebc8b602582a37` |
| `code/verify_universal.py` | `03e937a6d445b8df16358b22af34695c933933f20e600cbfea892dbcc3acb9fa` |
| `code/universal_verification_results.json` | `bea9c82577b8b3888c21f9196ac05f3986d6b87509b4ad79332713cda3c8a76c` |
| `lean/FullOddBeckHosten/Core.lean` | `d0b5478ecc22db67dd1bd0c1d3e8be9d7bc84fc6112f29826dc11e04b08a7daf` |
| `lean/AxiomCheck.lean` | `73e5c231b46745edb20fe0f8e044f9f7b6631043d361483d64af5e841d3f76a7` |
