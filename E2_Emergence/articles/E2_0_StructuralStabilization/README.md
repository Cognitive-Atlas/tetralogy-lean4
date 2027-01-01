# Lean 4 Verification Archive — Structural Stabilization and Spectral Truncation in Nonlinear Wave Models

**Toolchain**: `leanprover/lean4:v4.36.0-rc2` (pure Lean 4 core — **ZERO Mathlib**, **ZERO `sorry`**, **ZERO custom axioms**, **ZERO `native_decide`**).

Self-contained formal verification of the deductive stability, 1D Soler spectral symmetry, and one-body spectral truncation theorems:
- `DispersiveAndSoler1D.lean`: Dispersive decay elimination of uniform localization (Theorem 1), exact 1D Soler core effective mass `m_eff(0) = 2 omega - m` and sign-reversal threshold `omega_c = m/2` (Eq. 3), exact charge-conjugation anticommutation pairing `+omega <-> -omega` and spatial parity commutation in the 1D Soler Dirac spectrum (Theorem 2), and positive crossover decay scale `m^2 - omega^2 > 0`.
- `SpectralTruncation.lean`: Formal `SpectralProjectionSystem` (Definition 2), exact one-body spectral indistinguishability `DeltaK(NL) - DeltaK(lin) = 0` (Theorem 3a), explicit non-injectivity witness (Theorem 3b), and constructive separation of the frozen one-body operator `H_op[F*]` from the Fréchet/Bogoliubov–de Gennes linearization `L_+` (two nonlinear models with identical `H_op[F*]` yet opposite signs of `L_+`, Theorem 3c).
- `CheckNegative.lean`: Anti-triviality and sharpness witnesses (`N1..N3`).
- `CheckAxioms.lean`: `#print axioms` audit across every public theorem.

## Verification

```bash
lake build E2_0_StructuralStabilization E2_0_StructuralStabilization.CheckAxioms
```
