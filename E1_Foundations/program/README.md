# E1 Foundation Programme — GitHub-Only Assembly & Cross-Article Bridges

**Toolchain**: `leanprover/lean4:v4.36.0-rc2` (pure Lean 4 core — **ZERO Mathlib**, **ZERO `sorry`**, **ZERO custom axioms**, **ZERO `native_decide`**).

This directory is the **programme-level GitHub assembly layer**. It imports the six untouched standalone article packages under `../articles/` via local Lake path dependencies (`lakefile.toml`) and verifies their cumulative deductive coherence without polluting any journal-facing article archive.

## Contents

- `E1_Foundations/Bridges/Bridge_E1I_to_E1III.lean` *(typed-adapter bridge)*: Triad-to-Probe correspondence (`triadToEmbeddedProbe`, Prop. 0) -> `EmbeddedProbe`, Lorentz invariance, Toeplitz non-commutativity, complex local tomography (`E1-III`).
- `E1_Foundations/Bridges/Bridge_E1III_to_E1IV.lean` *(typed-adapter bridge)*: Explicit type-level resolution (`triadToRecordProjection`) of surjective record projection (`Pi_rec`) vs. non-surjective ensemble screening (`Pi_ens`), habitat incompatibility, and Gisin–Polchinski separation (`E1-IV`).
- `E1_Foundations/Bridges/Bridge_E1II_III_to_E1VI.lean` *(typed-adapter bridge)*: Cumulative Double-Solution Necessity Theorem — plugs `E1-II` (`ssr_soliton_obeys_von_laue`, `omega_0 > 0`) and `E1-III` (`LorentzBoost`) via `ssrBoostToClock` into `E1-VI` to prove Phase Harmony, `v * v_phi = c^2`, relativistic dispersion, exact inertial momentum `P_boost = gamma M_sol v`, collective CM phase harmony, and the Derrick-derived general soliton virial law.
- `E1_Foundations/Bridges/Bridge_E1I_to_E1II.lean` *(Cartesian assembly witness — no cross-type adapter)*: Jointly certifies Objectivity Triad / MRL + LHV no-go (`E1-I`) alongside 3D Derrick elimination and SSR von Laue balance `S_1 = 0` (`E1-II`).
- `E1_Foundations/Bridges/Bridge_E1III_to_E1V.lean` *(Cartesian assembly witness — no cross-type adapter)*: Pairs 6-syntax lattice incomparability (`E1-III`) with mode-resolved `(S_mode / hbar, eta_mode = Delta E_{pi->mode} / Delta E_mode)` LIGO/BBH/Lunar separation, AQFT–Diff center obstruction, and exact photon `xi_1 = xi_2 = 0` (`E1-V`).
- `E1_Foundations/OpenFrontiers.lean` *(non-theorem metadata)*: Transparent, zero-axiom metadata registry of the 8 open foundational boundaries (`OP-E1-1..4` for `E1-I..IV/VI` and `OP-E1-5..8` for `E1-V`), intentionally excluded from `#print axioms` and audited scientific theorem counts.
- `E1_Foundations/Assembly.lean`: End-to-end `e1_foundations_master_certificate`.
- `E1_Foundations/CheckAxioms.lean`: `#print axioms` audit on the 3 typed-adapter bridges, 2 Cartesian assembly witnesses, and 1 master certificate (`6` audited scientific declarations).

## Verification

```bash
lake build E1_Foundations E1_Foundations.CheckAxioms
```
