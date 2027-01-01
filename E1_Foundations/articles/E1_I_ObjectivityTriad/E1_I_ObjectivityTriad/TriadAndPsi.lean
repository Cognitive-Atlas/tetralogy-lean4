/-
  E1_I_ObjectivityTriad.TriadAndPsi
  Formalizes the finite algebraic and structural core of the Objectivity Triad:
    - The Objectivity Triad (NSP, RIP, MOP) on explicit ontological-interface systems
      wired directly to the Bell-CHSH local bound (`BellCHSH.bell_chsh_inequality`)
      and cleanly separating branch-level MOP (`SatisfiesMOP`) from single-record
      ontological parsimony selection (`SatisfiesOSelection` / O-selection),
      matching Remark 8 and Remark 12 verbatim;
    - Proposition 2 & Proposition 4: Strict 4-axis mutual independence of
      `(NSP, RIP, MOP, O-Selection)` proved by FIVE concrete finite models with
      genuine non-identity symmetry actions and LHV Bell-CHSH wiring;
    - Lemma 1 (MRL — Manifestation Robustness Lemma): derived structural consequences
      (disjoint partition by readout fibers `[phi]_l`, symmetry orbit invariance,
      record realization, and strict non-realizability by ANY `LocalOntologicalModel`,
      with zero bare field projections);
    - Propositions 6-7: Explicit finite witness proving psi-onticity (disjoint
      preparation supports) is strictly compatible with a non-injective many-to-one
      forward readout map Pi_rec (psi-ontic yet descriptively incomplete).

  Pure Lean 4 core (ZERO Mathlib, ZERO sorry, ZERO custom axioms, ZERO native_decide).
-/
import E1_I_ObjectivityTriad.BellCHSH

namespace E1_I_ObjectivityTriad.TriadAndPsi

open E1_I_ObjectivityTriad.BellCHSH

/-- Abstract ontological-interface system with:
    - ontic state space G
    - macroscopic record space L
    - forward readout map Pi_rec : G -> L (used on single-outcome systems)
    - relational manifestation predicate `manifests : G -> L -> Prop`
      (allows modeling multi-branch / non-definite systems cleanly)
    - representational symmetry action act : Sym -> G -> G
    - rational CHSH correlation ratio `chshNum / chshDen` (`chshDen > 0`)
      directly confronting the local-factorizable Bell bound `|S| <= 2`. -/
structure OnticInterfaceSystem where
  G         : Type
  L         : Type
  Sym       : Type
  piRec     : G → L
  manifests : G → L → Prop
  act       : Sym → G → G
  chshNum   : Int
  chshDen   : Int
  hDenPos   : 0 < chshDen

/-- Axiom 1 (NSP): Non-Separability Principle — composite correlations strictly
    exceed the Bell-CHSH local-factorizable bound `2` (`chshNum > 2 * chshDen`). -/
def SatisfiesNSP (S : OnticInterfaceSystem) : Prop :=
  2 * S.chshDen < S.chshNum

/-- Axiom 2 (RIP): Representation Invariance Principle —
    changing descriptive representation preserves both the readout map and
    the manifested record relation identically. -/
def SatisfiesRIP (S : OnticInterfaceSystem) : Prop :=
  (∀ (g : S.Sym) (phi : S.G), S.piRec (S.act g phi) = S.piRec phi) ∧
  (∀ (g : S.Sym) (phi : S.G) (d : S.L), S.manifests (S.act g phi) d ↔ S.manifests phi d)

/-- Axiom 3 (MOP — Manifestational Objectivity Principle, branch-level per Remark 8 & Remark 12):
    every record type `d : L` is stably manifested by some ontic configuration in its readout fiber
    (`piRec phi = d ∧ manifests phi d`), without yet forbidding multi-branch Everettian proliferation. -/
def SatisfiesBranchMOP (S : OnticInterfaceSystem) : Prop :=
  ∀ d : S.L, ∃ phi : S.G, S.piRec phi = d ∧ S.manifests phi d

/-- Alias aligning `SatisfiesMOP` verbatim with Remark 8 & Remark 12 (branch-wise MOP). -/
abbrev SatisfiesMOP (S : OnticInterfaceSystem) : Prop :=
  SatisfiesBranchMOP S

/-- Methodological Parsimony Selection (O-Selection / Proposition 4 & Remark 8):
    every ontic state manifests a UNIQUE definite single-run record consistent with `piRec`
    (setting aside multi-branch proliferation on ontological-parsimony grounds). -/
def SatisfiesOSelection (S : OnticInterfaceSystem) : Prop :=
  ∀ (phi : S.G) (d : S.L), S.manifests phi d ↔ S.piRec phi = d

/-- Any system obeying O-Selection has strictly single-valued manifestation
    (at most one definite macroscopic record per run). -/
theorem oselection_implies_single_definite_record (S : OnticInterfaceSystem)
    (hSel : SatisfiesOSelection S)
    (phi : S.G) (d1 d2 : S.L)
    (h1 : S.manifests phi d1) (h2 : S.manifests phi d2) : d1 = d2 := by
  have e1 : S.piRec phi = d1 := (hSel phi d1).mp h1
  have e2 : S.piRec phi = d2 := (hSel phi d2).mp h2
  rw [← e1, e2]

/-- The Objectivity Triad (`NSP, RIP, MOP` — branch-wise MOP per Remark 8). -/
structure ObjectivityTriad (S : OnticInterfaceSystem) : Prop where
  nsp : SatisfiesNSP S
  rip : SatisfiesRIP S
  mop : SatisfiesMOP S

/-- The Objectivity Triad supplemented by explicit single-record O-Selection (Proposition 4). -/
structure ObjectivityTriadWithSelection (S : OnticInterfaceSystem) : Prop extends ObjectivityTriad S where
  osel : SatisfiesOSelection S

/-- Readout equivalence fiber `[phi]_l = { phi : G | piRec phi = l }`. -/
def ReadoutFiber (S : OnticInterfaceSystem) (l : S.L) (phi : S.G) : Prop :=
  S.piRec phi = l

/-- **Consistency Bridge with `BellCHSH`**: Any finite weighted local hidden-variable
    model (`BellCHSH.LocalOntologicalModel`) violates `SatisfiesNSP` when embedded at its
    exact scaled CHSH ratio `(M.chshValue, M.D * M.D * M.totalWeight)`, proving NSP
    strictly rules out all local-factorizable measurement-independent models. -/
theorem lhv_model_violates_nsp (M : LocalOntologicalModel) (S : OnticInterfaceSystem)
    (h_num : S.chshNum = M.chshValue)
    (h_den : S.chshDen = M.D * M.D * M.totalWeight) :
    ¬ SatisfiesNSP S := by
  unfold SatisfiesNSP
  rw [h_num, h_den]
  have hb := (bell_chsh_inequality M).2
  grind

/-- **LEMMA 1 (MRL — Manifestation Robustness Lemma)**:
    Any system obeying the Objectivity Triad possesses:
      (1) non-empty manifested readout fibers `[phi]_l` covering every record `l : L`;
      (2) exact pairwise disjointness of distinct readout fibers (`ReadoutFiber` partitions `G`);
      (3) symmetry-orbit invariance of every readout fiber and its manifestation predicate;
      (4) strict impossibility of realization by ANY local factorizable hidden-variable
          model `M : LocalOntologicalModel` (derived constructively from `bell_chsh_inequality`). -/
theorem manifestation_robustness_lemma (S : OnticInterfaceSystem) (hT : ObjectivityTriad S) :
    (∀ l : S.L, ∃ phi : S.G, ReadoutFiber S l phi ∧ S.manifests phi l) ∧
    (∀ (phi : S.G) (l1 l2 : S.L),
      ReadoutFiber S l1 phi → ReadoutFiber S l2 phi → l1 = l2) ∧
    (∀ (l : S.L) (g : S.Sym) (phi : S.G),
      ReadoutFiber S l phi → S.manifests phi l →
      ReadoutFiber S l (S.act g phi) ∧ S.manifests (S.act g phi) l) ∧
    (∀ M : LocalOntologicalModel,
      ¬ (S.chshNum = M.chshValue ∧ S.chshDen = M.D * M.D * M.totalWeight)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro l
    rcases hT.mop l with ⟨phi, hpi, hman⟩
    exact ⟨phi, hpi, hman⟩
  · intro phi l1 l2 h1 h2
    unfold ReadoutFiber at h1 h2
    rw [← h1, h2]
  · intro l g phi hphi hman
    unfold ReadoutFiber at *
    exact ⟨by rw [hT.rip.1 g phi, hphi], (hT.rip.2 g phi l).mpr hman⟩
  · intro M ⟨hnum, hden⟩
    exact lhv_model_violates_nsp M S hnum hden hT.nsp

/-! ## Proposition 2 & Proposition 4: 4-Axis Independence via 5 Concrete Finite Models -/

/-- Concrete local factorizable hidden-variable model saturating `|S| = 2` (used to wire
    `modelNoNSP` directly to `BellCHSH.bell_chsh_inequality` rather than hardcoded constants). -/
def saturatingLocalModel : LocalOntologicalModel where
  nStates := 1
  D       := 1
  hD      := by omega
  weight  := fun _ => 1
  hWeight := fun _ _ => by omega
  a0      := fun _ => 1
  a1      := fun _ => 1
  b0      := fun _ => 1
  b1      := fun _ => 1
  ha0     := fun _ _ => by omega
  ha1     := fun _ _ => by omega
  hb0     := fun _ _ => by omega
  hb1     := fun _ _ => by omega

/-- Model 0: Full Triad + O-Selection witness (`G = Fin 4`, `L = Fin 2`, non-trivial swap
    `Sym = Bool` within each readout fiber, Tsirelson-compatible CHSH `2828/1000 > 2`). -/
def modelFullTriad : OnticInterfaceSystem where
  G := Fin 4
  L := Fin 2
  Sym := Bool
  piRec := fun x => ⟨x.val / 2, by omega⟩
  manifests := fun x d => (⟨x.val / 2, by omega⟩ : Fin 2) = d
  act := fun b x =>
    if b then
      match x.val with
      | 0 => ⟨1, by omega⟩
      | 1 => ⟨0, by omega⟩
      | 2 => ⟨3, by omega⟩
      | _ => ⟨2, by omega⟩
    else x
  chshNum := 2828
  chshDen := 1000
  hDenPos := by omega

theorem modelFullTriad_satisfies_all : ObjectivityTriadWithSelection modelFullTriad where
  nsp := by
    show (2 : Int) * 1000 < 2828
    omega
  rip := by
    have hpi : ∀ g x, modelFullTriad.piRec (modelFullTriad.act g x) = modelFullTriad.piRec x := by
      intro g x
      cases g
      · rfl
      · rcases x with ⟨v, hv⟩
        apply Fin.ext
        match v with
        | 0 | 1 | 2 | 3 => simp [modelFullTriad] <;> omega
    refine ⟨hpi, fun g x d => ?_⟩
    show modelFullTriad.piRec (modelFullTriad.act g x) = d ↔ modelFullTriad.piRec x = d
    rw [hpi g x]
  mop := by
    intro d
    match d with
    | ⟨0, _⟩ => exact ⟨⟨0, by omega⟩, rfl, by show (⟨0 / 2, by omega⟩ : Fin 2) = ⟨0, by omega⟩; rfl⟩
    | ⟨1, _⟩ => exact ⟨⟨2, by omega⟩, rfl, by show (⟨2 / 2, by omega⟩ : Fin 2) = ⟨1, by omega⟩; rfl⟩
  osel := fun _ _ => Iff.rfl

/-- Model 1 (Drops NSP only): Classical local factorizable system wired DIRECTLY to
    `saturatingLocalModel : LocalOntologicalModel` (`chshValue / (D^2 W) = 2`),
    while obeying RIP, MOP, and O-Selection identically. -/
def modelNoNSP : OnticInterfaceSystem :=
  { modelFullTriad with
    chshNum := saturatingLocalModel.chshValue
    chshDen := saturatingLocalModel.D * saturatingLocalModel.D * saturatingLocalModel.totalWeight
    hDenPos := by decide }

theorem modelNoNSP_witness :
    ¬ SatisfiesNSP modelNoNSP
    ∧ SatisfiesRIP modelNoNSP
    ∧ SatisfiesMOP modelNoNSP
    ∧ SatisfiesOSelection modelNoNSP := by
  refine ⟨lhv_model_violates_nsp saturatingLocalModel modelNoNSP rfl rfl,
          modelFullTriad_satisfies_all.rip,
          modelFullTriad_satisfies_all.mop,
          modelFullTriad_satisfies_all.osel⟩

/-- Model 2 (Drops RIP only): Frame-dependent readout obeying NSP (`2828/1000 > 2`),
    MOP, and O-Selection, violating RIP because `act true` swaps records `0 <-> 1`. -/
def modelNoRIP : OnticInterfaceSystem where
  G := Fin 2
  L := Fin 2
  Sym := Bool
  piRec := fun x => x
  manifests := fun x d => x = d
  act := fun b x => if b then ⟨1 - x.val, by omega⟩ else x
  chshNum := 2828
  chshDen := 1000
  hDenPos := by omega

theorem modelNoRIP_witness :
    SatisfiesNSP modelNoRIP
    ∧ ¬ SatisfiesRIP modelNoRIP
    ∧ SatisfiesMOP modelNoRIP
    ∧ SatisfiesOSelection modelNoRIP := by
  refine ⟨by show (2 : Int) * 1000 < 2828; omega, ?_, fun d => ⟨d, rfl, rfl⟩, fun _ _ => Iff.rfl⟩
  intro hrip
  have h0 := hrip.1 true ⟨0, by omega⟩
  have hval : (modelNoRIP.piRec (modelNoRIP.act true ⟨0, by omega⟩)).val =
              (modelNoRIP.piRec ⟨0, by omega⟩).val := congrArg Fin.val h0
  simp [modelNoRIP] at hval

/-- Model 3a (Obeys the FULL Triad `NSP ∧ RIP ∧ MOP`, drops ONLY `O-Selection` —
    Genuine Everettian Branching Witness matching Remark 8 & Remark 12 verbatim):
    Ontic states are branch pairs `(b0, b1) : Fin 2 x Fin 2`; a state `(b0, b1)` manifests
    record `d` iff `d = b0 ∨ d = b1`. Pure branch states `(0, 0)` and `(1, 1)` manifest a
    single definite record, while the superposed state `(0, 1)` manifests BOTH outcomes
    `0` and `1` simultaneously. Symmetry `act true` performs a genuine NON-IDENTITY branch
    exchange `(b0, b1) |-> (b1, b0)` preserving both `piRec` and `manifests`. -/
def modelEverettBranching : OnticInterfaceSystem where
  G := Fin 2 × Fin 2
  L := Fin 2
  Sym := Bool
  piRec := fun p => if p.1 = p.2 then p.1 else ⟨0, by omega⟩
  manifests := fun p d => d = p.1 ∨ d = p.2
  act := fun b p => if b then (p.2, p.1) else p
  chshNum := 2828
  chshDen := 1000
  hDenPos := by omega

theorem modelEverettBranching_witness :
    SatisfiesNSP modelEverettBranching
    ∧ SatisfiesRIP modelEverettBranching
    ∧ SatisfiesMOP modelEverettBranching
    ∧ ¬ SatisfiesOSelection modelEverettBranching
    ∧ modelEverettBranching.act true (⟨0, by omega⟩, ⟨1, by omega⟩)
        ≠ (⟨0, by omega⟩, ⟨1, by omega⟩) := by
  refine ⟨by show (2 : Int) * 1000 < 2828; omega, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro g p
      cases g
      · rfl
      · rcases p with ⟨a, b⟩
        show (if b = a then b else ⟨0, by omega⟩) = (if a = b then a else ⟨0, by omega⟩)
        by_cases h : a = b
        · subst h; simp
        · have h' : b ≠ a := fun heq => h heq.symm
          simp [h, h']
    · intro g p d
      cases g
      · exact Iff.rfl
      · exact Or.comm
  · intro (d : Fin 2)
    refine ⟨(d, d), ?_, Or.inl rfl⟩
    show (if d = d then d else ⟨0, by omega⟩) = d
    simp
  · intro hsel
    have h01 : modelEverettBranching.manifests (⟨0, by omega⟩, ⟨1, by omega⟩) ⟨1, by omega⟩ :=
      Or.inr rfl
    have heq : modelEverettBranching.piRec (⟨0, by omega⟩, ⟨1, by omega⟩) = ⟨1, by omega⟩ :=
      (hsel (⟨0, by omega⟩, ⟨1, by omega⟩) ⟨1, by omega⟩).mp h01
    simp [modelEverettBranching] at heq
  · intro heq
    have hf : (1 : Nat) = 0 := congrArg (fun p : Fin 2 × Fin 2 => p.1.val) heq
    omega

/-- Model 3b (Drops MOP only, retains NSP, RIP, and O-Selection):
    Single-outcome system whose readout map is constant (`piRec _ = 0`), so record `1` is
    never manifested; equipped with a genuine NON-IDENTITY fiber symmetry `x |-> 1 - x`. -/
def modelNoBranchMOP : OnticInterfaceSystem where
  G := Fin 2
  L := Fin 2
  Sym := Bool
  piRec := fun _ => ⟨0, by omega⟩
  manifests := fun _ d => (⟨0, by omega⟩ : Fin 2) = d
  act := fun b x => if b then ⟨1 - x.val, by omega⟩ else x
  chshNum := 2828
  chshDen := 1000
  hDenPos := by omega

/-- Alias matching Remark 8/12: `modelNoMOP` refutes MOP itself (NOT Everettian branching!). -/
abbrev modelNoMOP : OnticInterfaceSystem := modelNoBranchMOP

theorem modelNoBranchMOP_witness :
    SatisfiesNSP modelNoBranchMOP
    ∧ SatisfiesRIP modelNoBranchMOP
    ∧ ¬ SatisfiesMOP modelNoBranchMOP
    ∧ SatisfiesOSelection modelNoBranchMOP
    ∧ modelNoBranchMOP.act true ⟨0, by omega⟩ ≠ ⟨0, by omega⟩ := by
  refine ⟨by show (2 : Int) * 1000 < 2828; omega,
          ⟨fun _ _ => rfl, fun _ _ _ => Iff.rfl⟩,
          ?_,
          fun _ _ => Iff.rfl,
          ?_⟩
  · intro hmop
    rcases hmop ⟨1, by omega⟩ with ⟨phi, hphi, _⟩
    have hval : (0 : Nat) = 1 := congrArg Fin.val hphi
    omega
  · intro heq
    have hval : (1 : Nat) = 0 := congrArg Fin.val heq
    omega

theorem modelNoMOP_witness :
    SatisfiesNSP modelNoMOP ∧ SatisfiesRIP modelNoMOP ∧ ¬ SatisfiesMOP modelNoMOP :=
  ⟨modelNoBranchMOP_witness.1, modelNoBranchMOP_witness.2.1, modelNoBranchMOP_witness.2.2.1⟩

/-- **PROPOSITION 2 + PROPOSITION 4 (4-Axis Strict Independence: NSP, RIP, MOP, O-Selection)**:
    Proves full mutual independence of all FOUR structural axes via five concrete finite models
    (Full Triad + O-Selection, Classical local `¬NSP`, Frame-dependent `¬RIP`,
    Constant-readout `¬MOP`, and Everettian branching `Triad ∧ ¬OSelection`). -/
theorem triad_and_selection_4axis_independence :
    (∃ S, SatisfiesNSP S ∧ SatisfiesRIP S ∧ SatisfiesMOP S ∧ SatisfiesOSelection S) ∧
    (∃ S, ¬ SatisfiesNSP S ∧ SatisfiesRIP S ∧ SatisfiesMOP S ∧ SatisfiesOSelection S) ∧
    (∃ S, SatisfiesNSP S ∧ ¬ SatisfiesRIP S ∧ SatisfiesMOP S ∧ SatisfiesOSelection S) ∧
    (∃ S, SatisfiesNSP S ∧ SatisfiesRIP S ∧ ¬ SatisfiesMOP S ∧ SatisfiesOSelection S) ∧
    (∃ S, SatisfiesNSP S ∧ SatisfiesRIP S ∧ SatisfiesMOP S ∧ ¬ SatisfiesOSelection S) :=
  ⟨⟨modelFullTriad, modelFullTriad_satisfies_all.nsp, modelFullTriad_satisfies_all.rip,
      modelFullTriad_satisfies_all.mop, modelFullTriad_satisfies_all.osel⟩,
   ⟨modelNoNSP, modelNoNSP_witness⟩,
   ⟨modelNoRIP, modelNoRIP_witness⟩,
   ⟨modelNoBranchMOP, modelNoBranchMOP_witness.1, modelNoBranchMOP_witness.2.1,
      modelNoBranchMOP_witness.2.2.1, modelNoBranchMOP_witness.2.2.2.1⟩,
   ⟨modelEverettBranching, modelEverettBranching_witness.1, modelEverettBranching_witness.2.1,
      modelEverettBranching_witness.2.2.1, modelEverettBranching_witness.2.2.2.1⟩⟩

/-- **PROPOSITION 2 (Mutual Constraining / Strict Independence of the Triad)**:
    The Triad (`NSP, RIP, MOP`) is simultaneously consistent (`modelFullTriad`) and irreducible:
    for each of NSP, RIP, MOP there exists a finite system obeying the other two
    while refuting it via a non-trivial mathematical obstruction. -/
theorem triad_strict_independence :
    (∃ S, ObjectivityTriad S) ∧
    (∃ S, ¬ SatisfiesNSP S ∧ SatisfiesRIP S ∧ SatisfiesMOP S) ∧
    (∃ S, SatisfiesNSP S ∧ ¬ SatisfiesRIP S ∧ SatisfiesMOP S) ∧
    (∃ S, SatisfiesNSP S ∧ SatisfiesRIP S ∧ ¬ SatisfiesMOP S) :=
  ⟨⟨modelFullTriad, modelFullTriad_satisfies_all.toObjectivityTriad⟩,
   ⟨modelNoNSP, modelNoNSP_witness.1, modelNoNSP_witness.2.1, modelNoNSP_witness.2.2.1⟩,
   ⟨modelNoRIP, modelNoRIP_witness.1, modelNoRIP_witness.2.1, modelNoRIP_witness.2.2.1⟩,
   ⟨modelNoMOP, modelNoMOP_witness⟩⟩

/-! ## Propositions 6 & 7: Psi-Onticity Is Compatible With Many-to-One Readout Pi_rec -/

/-- Pure-state preparation supports on `modelFullTriad.G = Fin 4`:
    psi_0 prepares states in {0, 1}, psi_1 prepares states in {2, 3}. -/
def suppPsi0 (x : Fin 4) : Prop := x.val = 0 ∨ x.val = 1
def suppPsi1 (x : Fin 4) : Prop := x.val = 2 ∨ x.val = 3

/-- **PROPOSITIONS 6 & 7 (Psi-Ontic Yet Many-to-One Incomplete)**:
    In `modelFullTriad` (which satisfies the full Objectivity Triad + O-Selection):
      (i)  Distinct pure states psi_0, psi_1 have strictly DISJOINT preparation supports
           (psi-ontic);
      (ii) Forward readout Pi_rec is strictly NON-INJECTIVE inside BOTH supports
           (multiple distinct ontic microstates map to the same record).
    Therefore psi-onticity does NOT force injectivity of Pi_rec or completeness of psi. -/
theorem psi_ontic_compatible_with_many_to_one_piRec :
    (∀ x : Fin 4, ¬ (suppPsi0 x ∧ suppPsi1 x)) ∧
    (∃ x y : Fin 4, suppPsi0 x ∧ suppPsi0 y ∧ x ≠ y ∧ modelFullTriad.piRec x = modelFullTriad.piRec y) ∧
    (∃ x y : Fin 4, suppPsi1 x ∧ suppPsi1 y ∧ x ≠ y ∧ modelFullTriad.piRec x = modelFullTriad.piRec y) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x ⟨h0, h1⟩
    rcases h0 with h | h <;> rcases h1 with h' | h' <;> omega
  · refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, Or.inl rfl, Or.inr rfl, ?_, rfl⟩
    intro h; injection h with hv; omega
  · refine ⟨⟨2, by omega⟩, ⟨3, by omega⟩, Or.inl rfl, Or.inr rfl, ?_, rfl⟩
    intro h; injection h with hv; omega

end E1_I_ObjectivityTriad.TriadAndPsi
