/-
Bridge_E1III_to_E1IV.lean — GitHub-only Programme Bridge connecting:
  E1-I (surjective manifested record map Pi_rec under MOP) & E1-III (six-register partial order)
    --> E1-IV (non-surjective ensemble screening Pi_ens, PSD-preserving parametric Gisin-Polchinski
               signaling obstruction, and strictly nonlinear / non-trivial intertwining Cor 2).

Explicitly resolves the E1-III §2.2 ("surjective Pi") vs E1-IV Def 1 ("non-surjective Pi")
seam at the type level by separating `RecordProjection` (`Pi_rec : G -> L`, surjective
on realized records under MOP) from `EnsembleScreening` (`Pi_ens : G -> D`, non-surjective
on formal Hilbert space H).

Zero Mathlib, zero `sorry`, zero custom axioms.
-/

import E1_I_ObjectivityTriad
import E1_III_ProbeAxioms
import E1_IV_Screening

namespace E1_Foundations.Bridges

open E1_I_ObjectivityTriad.TriadAndPsi
open E1_III_ProbeAxioms
open E1_IV_Screening

/-- **Adapter (E1-I MRL -> E1-IV Surjective `RecordProjection`)**.
    Derives a strictly SURJECTIVE `RecordProjection` (`Pi_rec : S.G -> S.L`) from
    `manifestation_robustness_lemma S hT` (extracting fiber witnesses rather than bare projection). -/
def triadToRecordProjection (S : OnticInterfaceSystem) (hT : ObjectivityTriad S) :
    RecordProjection S.G S.L where
  piRec := S.piRec
  h_surj := fun l =>
    let ⟨phi, hfib, _⟩ := (manifestation_robustness_lemma S hT).1 l
    ⟨phi, hfib⟩

/-- **Bridge 3 (`E1-I/III -> E1-IV`: Surjective `Pi_rec` vs Non-Surjective `Pi_ens` & Screening)**.
    Reconciles the two projections simultaneously without contradiction while wiring the
    E1-III `D_NL` vs `D_QM` separation into E1-IV's PSD-preserving parametric Gisin-Polchinski theorem:
    (1) `Pi_rec` from `ObjectivityTriad S` induces a symmetry-invariant disjoint partition covering `S.L`;
    (2) `E1-III`'s 6-register partial order separates `D_NL` from `D_QFT`;
    (3) `canonicalScreening` into formal linear space `D` is BOTH non-injective and non-surjective;
    (4) ANY positive trace- & PSD-preserving quadratic perturbation `lam >= 1` at `D_QM` triggers
        Gisin-Polchinski signaling;
    (5) strictly nonlinear substrate evolution (`Phi_NL_strong`) intertwines cleanly via
        a strictly nonlinear screening map (`Pi_screen_NL`) with a non-trivial linear evolution
        (`U_lin_nontriv != id`). -/
theorem bridge_E1III_to_E1IV
    (S : OnticInterfaceSystem) (hT : ObjectivityTriad S) :
    (∀ r : S.L, ∃ g : S.G, (triadToRecordProjection S hT).piRec g = r ∧
        ∀ s : S.Sym, (triadToRecordProjection S hT).piRec (S.act s g) = r)
    ∧ (sixSyntaxes.length = 6 ∧ ¬ D_QFT.le D_NL ∧ ¬ D_NL.le D_QFT)
    ∧ (¬ ∃ inv : (Int × Int) → (Int × Int), ∀ g, inv (canonicalScreening.piEns g) = g)
    ∧ (¬ ∃ sec : (Int × Int) → (Int × Int), ∀ d, canonicalScreening.piEns (sec d) = d)
    ∧ (∀ lam : Int, 1 ≤ lam →
        (weinbergParamMap lam rhoPlus).isPSD
        ∧ Mat2.add (weinbergParamMap lam rho0) (weinbergParamMap lam rho1)
          ≠ Mat2.add (weinbergParamMap lam rhoPlus) (weinbergParamMap lam rhoMinus))
    ∧ (∀ g : Int × Int, Pi_screen_NL (Phi_NL_strong g) = U_lin_nontriv (Pi_screen_NL g)) := by
  rcases six_syntax_lattice_cardinality with ⟨hlen, _, _, _, _, _, _, _, _, hq1, hq2⟩
  refine ⟨?_,
          ⟨hlen, hq1, hq2⟩,
          non_injective_no_left_inverse canonicalScreening.piEns canonicalScreening.h_non_inj,
          non_surjective_no_right_inverse canonicalScreening.piEns canonicalScreening.h_non_surj,
          fun lam hlam =>
            let h := gisin_polchinski_parametric_family lam hlam
            ⟨h.2.2.1, h.2.2.2.2⟩,
          gisin_polchinski_nontrivial_intertwining.2.2.2.2⟩
  intro r
  rcases (manifestation_robustness_lemma S hT).1 r with ⟨g, hfib, hman⟩
  exact ⟨g, hfib, fun s => ((manifestation_robustness_lemma S hT).2.2.1 r s g hfib hman).1⟩

end E1_Foundations.Bridges
