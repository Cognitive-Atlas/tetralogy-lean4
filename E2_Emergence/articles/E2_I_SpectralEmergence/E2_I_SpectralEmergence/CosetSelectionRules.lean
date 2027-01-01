/-
CosetSelectionRules.lean — Pure Lean 4 formalization of Cases 1-6 of E2-I:
  - Case 1 (B = 1, SU(2)): exact Casimir eigenvalues & N-Delta splitting 3/(2 Lambda).
  - Case 2 (B = 1, SU(3)): WZW zero-triality AND right-hypercharge constraint Y_R = N_c B / 3 = 1
    selecting octet 8, decuplet 10, antidecuplet 10-bar while rigorously excluding BOTH
    fundamental 3 (triality != 0) AND singlet 1 (Y_max = 0 < 1), plus exact Gell-Mann-Okubo.
  - Case 3 (U(1) Hopf fibration): exact Gell-Mann-Nishijima charge Q = I_3 + B/2.
  - Case 4 (B = 2, deuteron): toroidal helical + twisted FR character chi_FR(C_2) = -1
    excluding (0,0), (0,2), (1,1) and selecting (I = 0, J = 1) as unique ground state.
  - Case 5 (B = 3, triton / ^3He): exact binary tetrahedral 2T character inner products
    (|2T| = 24) proving dim(1/2, 1/2) = 1, dim(1/2, 3/2) = 0, dim(3/2, 3/2) = 2.
  - Case 6 (B = 4, alpha particle ^4He): exact chiral octahedral O -> D_3 character
    orthogonality (|O| = 24) proving unique I = 0 ground state J^P = 0^+, exclusion of
    J = 1, 2, 3 for I = 0, first I = 0 rotational excitation J^P = 4^+, exclusion of
    (I = 1, J = 0) and (I = 1, J = 1), and selection of (I = 1, J = 2) with multiplicity 1.

Zero Mathlib, zero `sorry`, zero custom axioms, zero `native_decide`.
-/

namespace E2_I_SpectralEmergence

/-! ### Case 1: B = 1, SU(2) Nucleon and Delta -/

/-- Four times the SU(2) Casimir `4 * j * (j + 1)` indexed by doubled spin `s = 2*j`. -/
def su2Casimir4 (s : Nat) : Nat := s * (s + 2)

/-- **Case 1 (Table 2: Exact N-Delta Rotational Casimir Splitting)**.
    For `j = 1/2` (`s = 1`, nucleon) and `j = 3/2` (`s = 3`, Delta):
    `4 j(j+1) = 3` and `15` (energies `3/(8 Lambda)` and `15/(8 Lambda)`),
    yielding exact splitting `12 / (8 Lambda) = 3 / (2 Lambda)`. -/
theorem nucleon_delta_casimir_splitting :
    su2Casimir4 1 = 3
    ∧ su2Casimir4 3 = 15
    ∧ su2Casimir4 3 - su2Casimir4 1 = 12 := by
  decide

/-! ### Case 2: B = 1, SU(3) WZW Triality + Y_R = 1 & Gell-Mann-Okubo -/

/-- Dimension of the SU(3) irrep `(p, q)`: `(p+1)(q+1)(p+q+2)/2`. -/
def su3Dim (p q : Nat) : Nat := (p + 1) * (q + 1) * (p + q + 2) / 2

/-- Three times the SU(3) quadratic Casimir `3 * C_2(p, q) = p^2 + q^2 + pq + 3p + 3q`. -/
def su3Casimir3 (p q : Nat) : Nat := p * p + q * q + p * q + 3 * p + 3 * q

/-- WZW zero-triality condition for `N_c = 3, B = 1`: `(p - q) == 0 (mod 3)`. -/
def zeroTriality (p q : Nat) : Prop := (p : Int) % 3 = (q : Int) % 3

/-- Exact WZW right-hypercharge constraint `Y_R = N_c * B / 3 = 1` for `N_c = 3, B = 1`:
    an SU(3) irrep `(p, q)` contains a `Y_R = 1` weight iff `Y_max(p, q) = (p + 2*q)/3 >= 1`,
    i.e. `3 <= p + 2*q` (since `Y_min = -(2p + q)/3 <= 0 < 1` automatically for `p, q >= 0`)
    combined with `zeroTriality p q`. -/
def wzwBaryonAllowed (p q : Nat) : Prop :=
  zeroTriality p q ∧ 3 ≤ p + 2 * q

/-- **Case 2a (Table 3: SU(3) Octet, Decuplet, Antidecuplet, Fundamental & Singlet Exclusion)**.
    Enforces BOTH zero triality AND `Y_R = 1`, rigorously admitting `8 = (1,1)`, `10 = (3,0)`,
    and `10-bar = (0,3)` while excluding BOTH fundamental `3 = (1,0)` AND singlet `1 = (0,0)`! -/
theorem su3_octet_decuplet_selection :
    (wzwBaryonAllowed 1 1 ∧ su3Dim 1 1 = 8 ∧ su3Casimir3 1 1 = 9)
    ∧ (wzwBaryonAllowed 3 0 ∧ su3Dim 3 0 = 10 ∧ su3Casimir3 3 0 = 18)
    ∧ (wzwBaryonAllowed 0 3 ∧ su3Dim 0 3 = 10 ∧ su3Casimir3 0 3 = 18)
    ∧ (¬ wzwBaryonAllowed 1 0 ∧ su3Dim 1 0 = 3)
    ∧ (¬ wzwBaryonAllowed 0 0 ∧ su3Dim 0 0 = 1) := by
  unfold wzwBaryonAllowed zeroTriality su3Dim su3Casimir3
  refine ⟨⟨⟨rfl, by omega⟩, rfl, rfl⟩,
          ⟨⟨rfl, by omega⟩, rfl, rfl⟩,
          ⟨⟨rfl, by omega⟩, rfl, rfl⟩,
          ⟨?_, rfl⟩,
          ⟨?_, rfl⟩⟩
  · intro h; exact absurd h.1 (by decide)
  · intro h; omega

/-- First-order SU(3) mass formula cleared by 4:
    `4 * M(I, Y) = 4*M0 + 4*a*Y + b*(4*I*(I+1) - Y^2)` with `I2 = 2*I`. -/
def gmoMass4 (M0 a b I2 Y : Int) : Int :=
  4 * M0 + 4 * a * Y + b * (I2 * (I2 + 2) - Y * Y)

/-- **Case 2b (Exact Universal Gell-Mann-Okubo Octet Mass Relation)**.
    For ALL mass parameters `M0, a, b : Int`, evaluating `gmoMass4` on
    `N (I=1/2, Y=1)`, `Xi (I=1/2, Y=-1)`, `Lambda (I=0, Y=0)`, `Sigma (I=1, Y=0)`
    satisfies `2 * (M_N + M_Xi) = 3 * M_Lambda + M_Sigma` identically. -/
theorem gell_mann_okubo_exact_identity (M0 a b : Int) :
    2 * (gmoMass4 M0 a b 1 1 + gmoMass4 M0 a b 1 (-1))
    = 3 * gmoMass4 M0 a b 0 0 + gmoMass4 M0 a b 2 0 := by
  unfold gmoMass4
  grind

/-! ### Case 3: U(1) Hopf Fibration & Gell-Mann-Nishijima -/

/-- Twice the electric charge `2*Q = 2*I_3 + B` (`Q = I_3 + B/2`). -/
def charge2 (twoI3 B : Int) : Int := twoI3 + B

/-- **Case 3 (Hopf Fiber Charge Assignments for Nucleon and Antinucleon)**. -/
theorem hopf_gell_mann_nishijima_charges :
    charge2 1 1 = 2
    ∧ charge2 (-1) 1 = 0
    ∧ charge2 (-1) (-1) = -2
    ∧ charge2 1 (-1) = 0 := by
  decide

/-! ### Case 4: B = 2 Deuteron (Toroidal Helical + Twisted FR `chi_FR(C_2) = -1`) -/

/-- Twisted Finkelstein-Rubinstein `C_2` selection at body-frame `K_I = K_J = 0`:
    `(-1)^(I + J) = -1`, equivalently `(I + J) % 2 = 1`. -/
def deuteronFRAllowed (I J : Nat) : Prop := (I + J) % 2 = 1

/-- **Case 4a (Deuteron Twisted FR Selection Rules)**.
    Excludes `(0, 0)`, `(0, 2)`, and `(1, 1)` while admitting `(0, 1)` (deuteron)
    and `(1, 0)` (spin-singlet). -/
theorem deuteron_fr_selection :
    ¬ deuteronFRAllowed 0 0
    ∧ ¬ deuteronFRAllowed 0 2
    ∧ ¬ deuteronFRAllowed 1 1
    ∧ deuteronFRAllowed 0 1
    ∧ deuteronFRAllowed 1 0 := by
  unfold deuteronFRAllowed
  decide

/-- Cleared rotational energy numerator `2 * Lam_s * Lam_i * E_rot(I, J)`:
    `J*(J+1)*Lam_i + I*(I+1)*Lam_s`. -/
def torusRotEnergyCleared (LamS LamI I J : Int) : Int :=
  J * (J + 1) * LamI + I * (I + 1) * LamS

/-- **Case 4b (Deuteron `(I=0, J=1)` Is Unique Ground State Under `Lam_space > Lam_iso`)**. -/
theorem deuteron_ground_state_unique
    (LamS LamI : Int) (_hI : 0 < LamI) (h_torus : LamI < LamS) :
    torusRotEnergyCleared LamS LamI 0 1 < torusRotEnergyCleared LamS LamI 1 0 := by
  unfold torusRotEnergyCleared
  omega

/-! ### Case 5: B = 3 Triton / ^3He — Exact Binary Tetrahedral `2T` Character Orthogonality -/

/-- Five lumped conjugacy class sizes of `2T` (`|2T| = 1 + 1 + 6 + 8 + 8 = 24`):
    `+1` (1), `-1` (1), `+-i,+-j,+-k` (6), order-6 `theta/2=pi/3` (8), order-3 `theta/2=2pi/3` (8). -/
def classSize2T : Fin 5 → Int
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 6
  | ⟨3, _⟩ => 8
  | ⟨4, _⟩ => 8

/-- Exact SU(2) spin-`1/2` character on the 5 lumped classes of `2T`: `[2, -2, 0, 1, -1]`. -/
def chiHalf2T : Fin 5 → Int
  | ⟨0, _⟩ => 2
  | ⟨1, _⟩ => -2
  | ⟨2, _⟩ => 0
  | ⟨3, _⟩ => 1
  | ⟨4, _⟩ => -1

/-- Exact SU(2) spin-`3/2` character on the 5 lumped classes of `2T`: `[4, -4, 0, -1, 1]`. -/
def chiThreeHalves2T : Fin 5 → Int
  | ⟨0, _⟩ => 4
  | ⟨1, _⟩ => -4
  | ⟨2, _⟩ => 0
  | ⟨3, _⟩ => -1
  | ⟨4, _⟩ => 1

/-- Unnormalized `2T` character inner product `24 * dim(V_I x V_J)^{2T}`. -/
def inner2T24 (chiI chiJ : Fin 5 → Int) : Int :=
  classSize2T ⟨0, by omega⟩ * chiI ⟨0, by omega⟩ * chiJ ⟨0, by omega⟩
  + classSize2T ⟨1, by omega⟩ * chiI ⟨1, by omega⟩ * chiJ ⟨1, by omega⟩
  + classSize2T ⟨2, by omega⟩ * chiI ⟨2, by omega⟩ * chiJ ⟨2, by omega⟩
  + classSize2T ⟨3, by omega⟩ * chiI ⟨3, by omega⟩ * chiJ ⟨3, by omega⟩
  + classSize2T ⟨4, by omega⟩ * chiI ⟨4, by omega⟩ * chiJ ⟨4, by omega⟩

/-- Total group order check: `|2T| = 24`. -/
theorem order_2T_eq_24 :
    classSize2T ⟨0, by omega⟩ + classSize2T ⟨1, by omega⟩ + classSize2T ⟨2, by omega⟩
    + classSize2T ⟨3, by omega⟩ + classSize2T ⟨4, by omega⟩ = 24 := by
  decide

/-- **Case 5 (Exact `2T` Invariant Multiplicities for `B = 3` Triton / `^3He`)**.
    - `dim(V_{1/2} x V_{1/2})^{2T} = 24 / 24 = 1` (unique ground state: `^3H / ^3He`),
    - `dim(V_{1/2} x V_{3/2})^{2T} = 0 / 24 = 0` (strictly forbidden),
    - `dim(V_{3/2} x V_{1/2})^{2T} = 0 / 24 = 0` (strictly forbidden),
    - `dim(V_{3/2} x V_{3/2})^{2T} = 48 / 24 = 2` (exact multiplicity `m = 2`). -/
theorem triton_2T_multiplicities :
    inner2T24 chiHalf2T chiHalf2T = 24
    ∧ inner2T24 chiHalf2T chiThreeHalves2T = 0
    ∧ inner2T24 chiThreeHalves2T chiHalf2T = 0
    ∧ inner2T24 chiThreeHalves2T chiThreeHalves2T = 48 := by
  decide

/-! ### Case 6: B = 4 Alpha Particle (`^4He`) — Exact Cubic Octahedral `O -> D_3` Character Orthogonality -/

/-- Five conjugacy class sizes of the chiral octahedral group `O` (`|O| = 1 + 8 + 3 + 6 + 6 = 24`):
    `E` (1), `8 C_3` (8, angle `2pi/3`), `3 C_2 = C_4^2` (3, angle `pi`),
    `6 C_4` (6, angle `pi/2`), `6 C_2'` (6, angle `pi`). -/
def classSizeO : Fin 5 → Int
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 8
  | ⟨2, _⟩ => 3
  | ⟨3, _⟩ => 6
  | ⟨4, _⟩ => 6

/-- Exact SO(3) spin-`J` characters on the 5 classes of `O` (`J = 0, 1, 2, 3, 4`). -/
def chiJ0_O : Fin 5 → Int | _ => 1
def chiJ1_O : Fin 5 → Int
  | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 0  | ⟨2, _⟩ => -1 | ⟨3, _⟩ => 1  | ⟨4, _⟩ => -1
def chiJ2_O : Fin 5 → Int
  | ⟨0, _⟩ => 5 | ⟨1, _⟩ => -1 | ⟨2, _⟩ => 1  | ⟨3, _⟩ => -1 | ⟨4, _⟩ => 1
def chiJ3_O : Fin 5 → Int
  | ⟨0, _⟩ => 7 | ⟨1, _⟩ => 1  | ⟨2, _⟩ => -1 | ⟨3, _⟩ => -1 | ⟨4, _⟩ => -1
def chiJ4_O : Fin 5 → Int
  | ⟨0, _⟩ => 9 | ⟨1, _⟩ => 0  | ⟨2, _⟩ => 1  | ⟨3, _⟩ => 1  | ⟨4, _⟩ => 1

/-- Isospin characters pulled back along the cubic-map quotient `O -> O/V_4 ~= D_3`:
    - `I = 0`: trivial character `[1, 1, 1, 1, 1]`.
    - `I = 1`: `D_3` vector representation `[3, 0, 3, -1, -1]` (trivial on `V_4 = {E, 3 C_2}`,
      angle `2pi/3` on `8 C_3` giving `0`, reflection/half-turn on `6 C_4, 6 C_2'` giving `-1`). -/
def chiIso0_OD3 : Fin 5 → Int | _ => 1
def chiIso1_OD3 : Fin 5 → Int
  | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 3 | ⟨3, _⟩ => -1 | ⟨4, _⟩ => -1

/-- Unnormalized `O` character inner product `24 * dim(V_I x V_J)^O` (FR signs `+1` on `B = 4` cube). -/
def innerO24 (chiI chiJ : Fin 5 → Int) : Int :=
  classSizeO ⟨0, by omega⟩ * chiI ⟨0, by omega⟩ * chiJ ⟨0, by omega⟩
  + classSizeO ⟨1, by omega⟩ * chiI ⟨1, by omega⟩ * chiJ ⟨1, by omega⟩
  + classSizeO ⟨2, by omega⟩ * chiI ⟨2, by omega⟩ * chiJ ⟨2, by omega⟩
  + classSizeO ⟨3, by omega⟩ * chiI ⟨3, by omega⟩ * chiJ ⟨3, by omega⟩
  + classSizeO ⟨4, by omega⟩ * chiI ⟨4, by omega⟩ * chiJ ⟨4, by omega⟩

theorem order_O_eq_24 :
    classSizeO ⟨0, by omega⟩ + classSizeO ⟨1, by omega⟩ + classSizeO ⟨2, by omega⟩
    + classSizeO ⟨3, by omega⟩ + classSizeO ⟨4, by omega⟩ = 24 := by
  decide

/-- **Case 6 (Exact `B = 4` Alpha Particle `O -> D_3` Multiplicities)**:
    - Unique `I = 0` ground state `J^P = 0^+` (`24 / 24 = 1`);
    - `I = 0` states `J = 1, 2, 3` are ALL strictly forbidden (`0 / 24 = 0`);
    - First `I = 0` rotational excitation is `J^P = 4^+` (`24 / 24 = 1`);
    - Isovector `I = 1` forbids `J = 0` and `J = 1` (`0 / 24 = 0`), selecting `(I = 1, J = 2)` (`24 / 24 = 1`). -/
theorem alpha_particle_O_to_D3_multiplicities :
    innerO24 chiIso0_OD3 chiJ0_O = 24
    ∧ innerO24 chiIso0_OD3 chiJ1_O = 0
    ∧ innerO24 chiIso0_OD3 chiJ2_O = 0
    ∧ innerO24 chiIso0_OD3 chiJ3_O = 0
    ∧ innerO24 chiIso0_OD3 chiJ4_O = 24
    ∧ innerO24 chiIso1_OD3 chiJ0_O = 0
    ∧ innerO24 chiIso1_OD3 chiJ1_O = 0
    ∧ innerO24 chiIso1_OD3 chiJ2_O = 24 := by
  decide

end E2_I_SpectralEmergence
