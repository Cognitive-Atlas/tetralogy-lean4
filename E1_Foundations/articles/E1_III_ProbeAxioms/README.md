# Lean 4 Verification Archive — Ontological Constraints on Epistemic Syntax

**Toolchain**: `leanprover/lean4:v4.36.0-rc2` (pure Lean 4 core — **ZERO Mathlib**, **ZERO `sorry`**, **ZERO custom axioms**, **ZERO `native_decide`**).

Self-contained formal verification of the deductive algebraic and kinematic results derived from the probe axioms A1–A3 (`31` audited theorems, `0` custom axioms):
- `ExactLorentz.lean`: Parametric embedded-probe structure `EmbeddedProbe` (`A1–A3`, zero global axioms), exact Lorentz interval invariance, boost reciprocity/inversion, subluminal relativistic velocity composition closure (Proposition 1), forward-cone probe kinematics wired directly to `EmbeddedProbe` (`embedded_probe_forward_cone`), and exact tachyon exclusion under Lorentz-covariant vacuum energy positivity (Proposition 3 Lemma).
- `ToeplitzNonComm.lean`: Koopman–von Neumann commutative diagonal control case (`C5`, plus arbitrary dimension `N >= 3` via `kvn_diagonal_commutes_N`), exact rank-2 and arbitrary-dimension `N >= 3` symmetric Toeplitz compression breaking commutativity of commuting observables (`[P A P, P B P] != 0`, `toeplitz_compression_noncomm_N`, Proposition 2 `C3`), and constructive inductive constitutive regress theorem (`C4`) proving computed non-zero Toeplitz commutator `[T_A(w_n), T_B]_{0,1} = 18 * w_n > 0` at every stage `n` and at any internal finite-energy limit probe `P_inf`.
- `SyntaxLatticeAndCPT.lean`: Clean type-level separation between operational syntax (`ConstraintSet`: `D_MC, D_QM, D_SR, D_QFT, D_GR`) and the probe-mediated nonlinear phase-space register (`DescriptiveRegister.nonlinearSubstrate` = `D_NL`), classical relaxation arrows, mutual incomparability of `D_QFT`, `D_GR`, and `D_NL` (`hbar_positive_survives_G_zero`, `classical_GR_survives_hbar_zero` (classical gravitational compactness `G*M` governing `C_S_GR` independently of `hbar`)), universal local-tomography selection of complex dimension `K = d^2` over real and quaternionic dimensions for all `d1, d2 >= 2` (Proposition 4), algebraic chiral conjugation involution witness (`prop5_chiral_conjugation_involution`), and exact radial hedgehog Dirac charge-conjugation involution `sigma_1 H_{-kappa}[-F] sigma_1 = -H_{+kappa}[+F]` (Proposition 6 Lemma 2).
- `CheckNegative.lean`: Anti-triviality and sharpness witnesses (`N1..N4`).
- `CheckAxioms.lean`: `#print axioms` audit across every theorem (`31` theorems).

## Verification

```bash
lake build E1_III_ProbeAxioms E1_III_ProbeAxioms.CheckAxioms
```
