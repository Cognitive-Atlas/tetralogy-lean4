# Lean 4 Verification Archive — Flavor and CP Violation in Strictly Four Dimensions: Modular No-Go Theorems and Collective Hopf-Sphere Unification

**Toolchain**: `leanprover/lean4:v4.36.0-rc2` (pure Lean 4 core — **ZERO Mathlib**, **ZERO `sorry`**, **ZERO custom axioms**, **ZERO `native_decide`**).

100% self-contained formal verification of the exact algebraic, modular, parity, and Hopf-bundle theorems (zero external dependencies, zero shared interfaces):
- `ExactRings.lean`: Exact Gaussian integers `Z[i]`, exact Eisenstein integers `Z[w]` (`w^2 + w + 1 = 0`), and exact `3 x 3` matrices over `Z[i]` and `Z[w]` with `mul`, `dag`, `det3`, and `isHermitian`.
- `KleinObstruction.lean`: Exact `S_4` Eisenstein-ring factorization and Ramanujan identity `E_4^3 - E_6^2 = 1728 Delta` (Proposition 1); Klein-coordinate interior-minimum obstruction for degree-1 invariants, exact degree-2 discriminant threshold `2 d_w F_2(x,0) = (2x+p)^2 + (p^2 - 4q)`, saddle instability and exact interior zero `u = 1 +- i` of `V_0`, and strict monotonicity in `w > 0` for all weight-zero (`4m + 6n = 12k`) positive modular monomials (Theorem 1); exact `Z_3`-averaging rank-1 collapse and commutator vanishing over `Z[w]` (Proposition 2).
- `ParityStrongCP.lean`: Universal constructive proof that every `3 x 3` Hermitian matrix over `Z[i]` has strictly real determinant (`(det3 M).im = 0`), exact universal-seesaw parity determinant reality `det(L * L^dag) >= 0` (`Im = 0`), exact `S_4` triplet combinatorics (`1 + 34 = 35`, `C(35,3) = 6545`), and binary polyhedral abelianization orders (`|Ab(2T)| = 3`, `|Ab(2O)| = 2`, `|Ab(2I)| = 1`).
- `HopfBundleConjugation.lean`: Exhaustive `Z`-classification of `U(1)`-fiber selection rules under `H~ = i sigma_2 H*` selecting uniquely Class 1 `(+-1, +-1, +-1, 0)` and Class 2 `(0, -+1, +-1, +-1)` for `N_g = 2|s| + 1 = 3` plus Majorana bundle charge `s_S = 2 s_N` (Theorem 2); exact determinant phase-exponent cancellation (`sum m = 0, M_H = 0`) versus post-crossing Fock-Darwin anomalous shift `sum m_u = +3` (Theorem 3); exact integer Standard Model gauge-charge table `(6Y, 4C_2, 2T_3R)` with `Tr_16(6Y) = 0` and `Tr_16((6Y)^2) = 120`; and exact CP-even reflection invariance of all 6 pairwise dot products alongside strict sign reversal of the chiral tetrahedron volume `V_tet -> -V_tet` on `Z^3` (Proposition 3).
- `CheckNegative.lean`: Anti-triviality sharpness witnesses (`N1..N8`) proving that relaxing any hypothesis breaks the corresponding theorem.
- `CheckAxioms.lean`: `#print axioms` audit across every public theorem and negative control.

## Verification

```bash
lake build E2_XIV_FlavorHopfUnification E2_XIV_FlavorHopfUnification.CheckAxioms
```
