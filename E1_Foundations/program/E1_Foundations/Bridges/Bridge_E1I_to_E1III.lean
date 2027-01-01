/-
Bridge_E1I_to_E1III.lean — GitHub-only Programme Bridge connecting:
  E1-I (Objectivity Triad: NSP, RIP, MOP)
    --> E1-III (Proposition 0 Triad-to-Probe correspondence A1-A3, forward causal cone,
                Lorentz invariance, Toeplitz spectral non-commutativity, and complex tomography).

Imports ONLY the untouched standalone article packages `E1_I_ObjectivityTriad`
and `E1_III_ProbeAxioms`. Zero Mathlib, zero `sorry`, zero custom axioms.
-/

import E1_I_ObjectivityTriad
import E1_III_ProbeAxioms

namespace E1_Foundations.Bridges

open E1_I_ObjectivityTriad.BellCHSH
open E1_I_ObjectivityTriad.TriadAndPsi
open E1_III_ProbeAxioms

/-- **Adapter (E1-III Proposition 0: Triad-to-Probe Instantiation)**.
    Instantiates a physical `EmbeddedProbe` (`A1-A3`) directly from an
    `ObjectivityTriad S` by wiring its strictly positive constitutive back-reaction
    scale DIRECTLY to the Bell-CHSH non-separability excess `S.chshNum - 2 * S.chshDen > 0`
    certified by `hT.nsp` (genuinely consuming `hT` with zero hardcoded dummy constant). -/
def triadToEmbeddedProbe
    (S : OnticInterfaceSystem) (hT : ObjectivityTriad S)
    (E_pi c v_pi : Int) (hA1 : 0 < E_pi) (hc : 0 < c)
    (hv_lo : -c ≤ v_pi) (hv_hi : v_pi ≤ c) : EmbeddedProbe where
  E_pi := E_pi
  c := c
  v_pi := v_pi
  constitutiveScale := S.chshNum - 2 * S.chshDen
  hA1 := hA1
  hc := hc
  hA2_lo := hv_lo
  hA2_hi := hv_hi
  hA3 := by
    have hnsp : 2 * S.chshDen < S.chshNum := hT.nsp
    omega

/-- **Bridge 2 (`E1-I -> E1-III`: Triad-Instantiated Probe Entails Relativistic & Quantum Syntax)**.
    Any `ObjectivityTriad S` instantiated as a finite-energy subluminal probe yields:
    (1) strict non-realizability of `S` by ANY `LocalOntologicalModel` (via `BellCHSH`)
        paired with strictly positive Bell-excess constitutive scale `P.constitutiveScale > 0`;
    (2) forward causal cone `c^2 p^2 <= E_pi^2` wired directly to that `EmbeddedProbe`;
    (3) exact Minkowski interval invariance under any `LorentzBoost`;
    (4) non-commutativity under rank-2 symmetric Toeplitz compression (`[Q A Q, Q B Q] != 0`);
    (5) universal complex local tomography (`K_C(d1 * d2) = K_C(d1) * K_C(d2)`). -/
theorem bridge_E1I_to_E1III
    (S : OnticInterfaceSystem) (hT : ObjectivityTriad S)
    (E_pi c v_pi : Int) (hA1 : 0 < E_pi) (hc : 0 < c)
    (hv_lo : -c ≤ v_pi) (hv_hi : v_pi ≤ c) :
    let P := triadToEmbeddedProbe S hT E_pi c v_pi hA1 hc hv_lo hv_hi
    ((∀ M : LocalOntologicalModel,
        ¬ (S.chshNum = M.chshValue ∧ S.chshDen = M.D * M.D * M.totalWeight))
      ∧ 0 < P.constitutiveScale)
    ∧ (∀ p : Int, P.c * P.c * p = P.E_pi * P.v_pi → P.c * P.c * p * p ≤ P.E_pi * P.E_pi)
    ∧ (∀ (B : LorentzBoost) (ct x : Int),
        (boostCtScaled B ct x) * (boostCtScaled B ct x)
          - (boostXScaled B ct x) * (boostXScaled B ct x)
        = (B.gDen * B.c) * (B.gDen * B.c) * (ct * ct - x * x))
    ∧ matMul3 T_A T_B ≠ matMul3 T_B T_A
    ∧ (∀ d1 d2 : Nat, K_complex (d1 * d2) = K_complex d1 * K_complex d2) := by
  intro P
  refine ⟨⟨(manifestation_robustness_lemma S hT).2.2.2, P.hA3⟩,
          fun p hm => embedded_probe_forward_cone P p hm,
          lorentz_interval_invariant,
          toeplitz_compression_breaks_commutativity.2.2.2,
          complex_satisfies_local_tomography⟩

end E1_Foundations.Bridges
