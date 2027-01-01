# Lean 4 Verification Archive — Syntactic Screening and the Nine Quantum Phenomena

**Toolchain**: `leanprover/lean4:v4.36.0-rc2` (pure Lean 4 core — **ZERO Mathlib**, **ZERO `sorry`**, **ZERO custom axioms**, **ZERO `native_decide`**).

Self-contained formal verification of the screening theorems, habitat incompatibility, bistochastic purity contraction, and Gisin–Polchinski separation (`5` modules, `583` non-blank lines, `24` audited theorems, `0` custom axioms):
- `ScreeningMap.lean`: Explicit type separation between surjective record projections (`Pi_rec : G -> L`) and non-surjective ensemble/state coarse-grainings (`Pi_ens : G -> D`), non-invertibility and nontrivial fiber multiplicity of non-injective screening (Definition 1), equivariant fiber blindness under substrate flow (Theorem 1(iii)), stationary one-body operator indistinguishability (§2.2), exact bistochastic/unital purity contraction (`bistochastic_unital_purity_contraction`), and the formal habitat incompatibility theorem proving no injective additive map can intertwine nonlinear substrate dynamics with linear Hilbert evolution (Proposition 12).
- `GisinPolchinskiSeparation.lean`: Exact integer-scaled `2 x 2` qubit density-matrix steering (`rho_0 + rho_1 = rho_+ + rho_- = I`) proving Gisin–Polchinski no-signaling violation across a general parametric **trace-preserving and PSD-preserving** (`Mat2.isPSD`) nonlinear family `weinbergParamMap lam` (`2*lam+1` normalization) for all `lam >= 1` plus global continuous Bloch-ball PSD certification `weinbergParamMap_psd_all_bloch_states` for all rational-scaled qubit states and all `lam >= 0` (Theorem 1(ii)), constructive existence witness of strictly nonlinear substrate dynamics (`Phi_NL_strong`) intertwining with non-trivial linear descriptive evolution (`U_lin_nontriv != id`) via a strictly nonlinear, non-injective, non-surjective screening map (`Pi_screen_NL`, Corollary 2 & Proposition 8), algebraic non-factorizability of Bell-correlated amplitudes (Definition 1.4), and the Jarrett–Bell scope theorem confirming kinematic non-separability with Parameter Independence and Measurement Independence obeys `|S| <= 2 W` (Proposition 4).
- `CheckNegative.lean`: Anti-triviality and sharpness witnesses (`N1..N5`), including universal linear-map no-signaling preservation (`N1`), non-unital amplitude-damping purification (`N4`), and non-signaling Popescu–Rohrlich box violation of CHSH when OI is dropped (`N5`).
- `CheckAxioms.lean`: `#print axioms` audit across every theorem (`24` theorems).

## Verification

```bash
lake build E1_IV_Screening E1_IV_Screening.CheckAxioms
```
