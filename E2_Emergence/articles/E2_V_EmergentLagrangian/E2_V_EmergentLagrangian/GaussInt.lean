/-
  E2_V_EmergentLagrangian.GaussInt
  Exact Gaussian integers Z[i] and exact finite matrix / block algebra primitives.
  Zero external dependencies, zero axioms, zero floating-point approximations.
-/

namespace E2_V_EmergentLagrangian

/-- Exact Gaussian integer `re + im * i` in Z[i]. -/
@[ext]
structure GaussInt where
  re : Int
  im : Int
  deriving DecidableEq, Repr

namespace GaussInt

def zero : GaussInt := ⟨0, 0⟩
def one  : GaussInt := ⟨1, 0⟩
def I    : GaussInt := ⟨0, 1⟩

def ofInt (n : Int) : GaussInt := ⟨n, 0⟩

def add (a b : GaussInt) : GaussInt := ⟨a.re + b.re, a.im + b.im⟩
def sub (a b : GaussInt) : GaussInt := ⟨a.re - b.re, a.im - b.im⟩
def neg (a : GaussInt) : GaussInt := ⟨-a.re, -a.im⟩
def mul (a b : GaussInt) : GaussInt := ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩
def conj (a : GaussInt) : GaussInt := ⟨a.re, -a.im⟩
def scaleInt (k : Int) (a : GaussInt) : GaussInt := ⟨k * a.re, k * a.im⟩

instance : Zero GaussInt := ⟨zero⟩
instance : One GaussInt := ⟨one⟩
instance : Add GaussInt := ⟨add⟩
instance : Sub GaussInt := ⟨sub⟩
instance : Neg GaussInt := ⟨neg⟩
instance : Mul GaussInt := ⟨mul⟩

@[simp] theorem zero_re : (0 : GaussInt).re = 0 := rfl
@[simp] theorem zero_im : (0 : GaussInt).im = 0 := rfl
@[simp] theorem one_re : (1 : GaussInt).re = 1 := rfl
@[simp] theorem one_im : (1 : GaussInt).im = 0 := rfl
@[simp] theorem I_re : I.re = 0 := rfl
@[simp] theorem I_im : I.im = 1 := rfl
@[simp] theorem add_re (a b : GaussInt) : (a + b).re = a.re + b.re := rfl
@[simp] theorem add_im (a b : GaussInt) : (a + b).im = a.im + b.im := rfl
@[simp] theorem sub_re (a b : GaussInt) : (a - b).re = a.re - b.re := rfl
@[simp] theorem sub_im (a b : GaussInt) : (a - b).im = a.im - b.im := rfl
@[simp] theorem neg_re (a : GaussInt) : (-a).re = -a.re := rfl
@[simp] theorem neg_im (a : GaussInt) : (-a).im = -a.im := rfl
@[simp] theorem mul_re (a b : GaussInt) : (a * b).re = a.re * b.re - a.im * b.im := rfl
@[simp] theorem mul_im (a b : GaussInt) : (a * b).im = a.re * b.im + a.im * b.re := rfl
@[simp] theorem conj_re (a : GaussInt) : a.conj.re = a.re := rfl
@[simp] theorem conj_im (a : GaussInt) : a.conj.im = -a.im := rfl
@[simp] theorem scaleInt_re (k : Int) (a : GaussInt) : (scaleInt k a).re = k * a.re := rfl
@[simp] theorem scaleInt_im (k : Int) (a : GaussInt) : (scaleInt k a).im = k * a.im := rfl

theorem add_zero (a : GaussInt) : a + 0 = a := by
  ext <;> simp

theorem zero_add (a : GaussInt) : 0 + a = a := by
  ext <;> simp

theorem sub_self (a : GaussInt) : a - a = 0 := by
  ext <;> simp

theorem mul_zero (a : GaussInt) : a * 0 = 0 := by
  ext <;> simp

theorem zero_mul (a : GaussInt) : 0 * a = 0 := by
  ext <;> simp

theorem mul_one (a : GaussInt) : a * 1 = a := by
  ext <;> simp

theorem one_mul (a : GaussInt) : 1 * a = a := by
  ext <;> simp

theorem mul_comm (a b : GaussInt) : a * b = b * a := by
  ext <;> simp [Int.mul_comm, Int.add_comm]

theorem add_comm (a b : GaussInt) : a + b = b + a := by
  ext <;> simp [Int.add_comm]

theorem add_assoc (a b c : GaussInt) : a + b + c = a + (b + c) := by
  ext <;> simp [Int.add_assoc]

theorem mul_add (a b c : GaussInt) : a * (b + c) = a * b + a * c := by
  ext <;> simp [Int.mul_add] <;> omega

theorem add_mul (a b c : GaussInt) : (a + b) * c = a * c + b * c := by
  ext <;> simp [Int.add_mul] <;> omega

theorem mul_assoc (a b c : GaussInt) : a * b * c = a * (b * c) := by
  ext <;> simp [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_assoc] <;> omega

theorem sub_eq_zero_iff (a b : GaussInt) : a - b = 0 ↔ a = b := by
  constructor
  · intro h
    ext
    · have h1 : a.re - b.re = 0 := congrArg GaussInt.re h
      omega
    · have h2 : a.im - b.im = 0 := congrArg GaussInt.im h
      omega
  · intro h; rw [h]; exact sub_self b

theorem conj_conj (a : GaussInt) : a.conj.conj = a := by
  ext <;> simp

theorem mul_I_I : I * I = neg one := by
  decide

end GaussInt

/-- Exact 2x2 matrix over Z[i]. -/
@[ext]
structure Mat2 where
  m00 : GaussInt
  m01 : GaussInt
  m10 : GaussInt
  m11 : GaussInt
  deriving DecidableEq, Repr

namespace Mat2

def zero : Mat2 := ⟨0, 0, 0, 0⟩
def id : Mat2 := ⟨1, 0, 0, 1⟩

def entry (A : Mat2) (i j : Fin 2) : GaussInt :=
  match i.val, j.val with
  | 0, 0 => A.m00
  | 0, 1 => A.m01
  | 1, 0 => A.m10
  | _, _ => A.m11

def add (A B : Mat2) : Mat2 :=
  ⟨A.m00 + B.m00, A.m01 + B.m01, A.m10 + B.m10, A.m11 + B.m11⟩

def sub (A B : Mat2) : Mat2 :=
  ⟨A.m00 - B.m00, A.m01 - B.m01, A.m10 - B.m10, A.m11 - B.m11⟩

def mul (A B : Mat2) : Mat2 :=
  ⟨ A.m00 * B.m00 + A.m01 * B.m10, A.m00 * B.m01 + A.m01 * B.m11,
    A.m10 * B.m00 + A.m11 * B.m10, A.m10 * B.m01 + A.m11 * B.m11 ⟩

def transpose (A : Mat2) : Mat2 := ⟨A.m00, A.m10, A.m01, A.m11⟩

def dag (A : Mat2) : Mat2 := ⟨A.m00.conj, A.m10.conj, A.m01.conj, A.m11.conj⟩

/-- Quaternion element q(a, b) = [[a, b], [-b*, a*]] in H embedded in M_2(C). -/
def ofQuat (a b : GaussInt) : Mat2 :=
  ⟨a, b, GaussInt.neg b.conj, a.conj⟩

end Mat2

/-- Exact 3x3 matrix over Z[i]. -/
abbrev Mat3 := Fin 3 → Fin 3 → GaussInt

namespace Mat3

def zero : Mat3 := fun _ _ => 0
def id : Mat3 := fun i j => if i = j then 1 else 0
def transpose (M : Mat3) : Mat3 := fun i j => M j i
def dag (M : Mat3) : Mat3 := fun i j => (M j i).conj
def scale (c : GaussInt) (M : Mat3) : Mat3 := fun i j => c * M i j

def mul (A B : Mat3) : Mat3 := fun i j =>
  A i ⟨0, by decide⟩ * B ⟨0, by decide⟩ j +
  A i ⟨1, by decide⟩ * B ⟨1, by decide⟩ j +
  A i ⟨2, by decide⟩ * B ⟨2, by decide⟩ j

end Mat3

/-- Exact 32x32 matrix over Z[i] acting on one-generation H_F = H_p (0..15) + H_pbar (16..31). -/
abbrev Mat32 := Fin 32 → Fin 32 → GaussInt

namespace Mat32

def zero : Mat32 := fun _ _ => 0

def add (A B : Mat32) : Mat32 := fun i j => A i j + B i j

def sub (A B : Mat32) : Mat32 := fun i j => A i j - B i j

def scale (c : GaussInt) (A : Mat32) : Mat32 := fun i j => c * A i j

def scaleInt (k : Int) (A : Mat32) : Mat32 := fun i j => GaussInt.scaleInt k (A i j)

def transpose (A : Mat32) : Mat32 := fun i j => A j i

def dag (A : Mat32) : Mat32 := fun i j => (A j i).conj

/-- Exact finite sum over Fin 32 (unrolled cleanly via foldl over Fin.list). -/
def sumFin32 (f : Fin 32 → GaussInt) : GaussInt :=
  (List.finRange 32).foldl (fun acc k => acc + f k) 0

def mul (A B : Mat32) : Mat32 := fun i j =>
  sumFin32 (fun k => A i k * B k j)

def comm (A B : Mat32) : Mat32 := sub (mul A B) (mul B A)

/-- Real-structure swap P_swap : H_p (0..15) <-> H_pbar (16..31). -/
def swapIdx (i : Fin 32) : Fin 32 :=
  if h : i.val < 16 then
    ⟨i.val + 16, by omega⟩
  else
    ⟨i.val - 16, by omega⟩

theorem swapIdx_involution (i : Fin 32) : swapIdx (swapIdx i) = i := by
  revert i
  decide

/-- Single-nonzero-term collapse for sumFin32. -/
private theorem foldl_add_zero_all (l : List (Fin 32)) (f : Fin 32 → GaussInt) (acc : GaussInt)
    (h : ∀ k ∈ l, f k = 0) :
    l.foldl (fun a k => a + f k) acc = acc := by
  induction l generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [h x (by simp), GaussInt.add_zero]
    exact ih acc (fun k hk => h k (by simp [hk]))

private theorem foldl_add_single (l : List (Fin 32)) (f : Fin 32 → GaussInt) (k0 : Fin 32) (acc : GaussInt)
    (hnodup : l.Nodup) (hmem : k0 ∈ l) (hzero : ∀ k ∈ l, k ≠ k0 → f k = 0) :
    l.foldl (fun a k => a + f k) acc = acc + f k0 := by
  induction l generalizing acc with
  | nil => cases hmem
  | cons x xs ih =>
    simp only [List.foldl_cons]
    have hnd := List.nodup_cons.mp hnodup
    by_cases hx : x = k0
    · subst hx
      exact foldl_add_zero_all xs f (acc + f x) (fun k hk =>
        hzero k (by simp [hk]) (fun heq => hnd.1 (heq ▸ hk)))
    · rw [hzero x (by simp) hx, GaussInt.add_zero]
      have hm : k0 ∈ xs := by
        rcases List.mem_cons.mp hmem with rfl | h'
        · exact absurd rfl hx
        · exact h'
      exact ih acc hnd.2 hm (fun k hk hne => hzero k (by simp [hk]) hne)

theorem sumFin32_zero (f : Fin 32 → GaussInt) (h : ∀ k : Fin 32, f k = 0) :
    sumFin32 f = 0 := by
  unfold sumFin32
  exact foldl_add_zero_all (List.finRange 32) f 0 (fun k _ => h k)

theorem sumFin32_single (f : Fin 32 → GaussInt) (k0 : Fin 32)
    (h : ∀ k : Fin 32, k ≠ k0 → f k = 0) :
    sumFin32 f = f k0 := by
  unfold sumFin32
  rw [foldl_add_single (List.finRange 32) f k0 0 (List.nodup_finRange 32) (List.mem_finRange k0)
    (fun k _ hne => h k hne), GaussInt.zero_add]

theorem sumFin32_eq_of_eq (f g : Fin 32 → GaussInt) (h : ∀ k : Fin 32, f k = g k) :
    sumFin32 f = sumFin32 g := by
  unfold sumFin32
  have hf : f = g := funext h
  rw [hf]

/-- Opposite algebra action b^o = J b* J^-1 = P_swap b^T P_swap. -/
def oppAction (B : Mat32) : Mat32 := fun i j =>
  B (swapIdx j) (swapIdx i)

/-- Unimodular gauge fluctuation action A + J A J^-1 = A - A^o for skew-Hermitian A. -/
def gaugeFluct (A : Mat32) : Mat32 := sub A (oppAction A)

/-- Matrix entry-wise equality predicate. -/
def matEq (A B : Mat32) : Prop := ∀ i j : Fin 32, A i j = B i j

end Mat32

end E2_V_EmergentLagrangian
