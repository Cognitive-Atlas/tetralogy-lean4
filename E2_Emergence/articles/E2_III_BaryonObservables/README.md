# Lean 4 Verification Archive — Baryon Observables as Projections of a Single Heat Kernel

**Toolchain**: `leanprover/lean4:v4.36.0-rc2` (pure Lean 4 core — **ZERO Mathlib**, **ZERO `sorry`**, **ZERO custom axioms**, **ZERO `native_decide`**).

*Scope note*: Numerical Hartree–Fock, L-BFGS-B minimization, and relativistic Thouless cranking belong to reproducible Python verification; this Lean 4 package certifies strictly exact algebraic and topological identities with zero numerical bluff.

## Verified Results
1. **Hedgehog Gilkey Densities `G_1, G_2` (§2.3)**: Strict non-positivity and exact sum-of-squares proof of the pointwise **Faddeev–Bogomolny topological lower bound** `(Fp^2 + 2 s^2) + s^2 (2 Fp^2 + s^2) >= 6 |Fp| s^2`.
2. **Grand-Spin Angular Channel Degeneracy (§2.1)**: Inductive closed form `sum_{K=0}^{K_max} (2K + 1) = (K_max + 1)^2` (`K_max = 5 -> 36`).
3. **Cranked `N - Delta` Splitting Ratio (§4.1)**: Exact rotational energy ratio `E_rot(3/2) / E_rot(1/2) = 5` and splitting `8 I * (E(3/2) - E(1/2)) = 12`.
4. **Pure-CQSM Spectral Laws**: Friedel–Levinson negative-continuum sign conservation, unified `N_f = 2` gap scaling (`f_pi^2 proportional to N_c N_f`), and exact non-relativistic Thouless enhancement check `(N_c + 2)/N_c = 5/3` at `N_c = 3`.
5. **Anti-Vacuity Negative Controls (`N1..N3`, including `K_max = 5 -> 36`)**.

## Verification

```bash
lake build E2_III_BaryonObservables E2_III_BaryonObservables.CheckAxioms
```
