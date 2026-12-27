import Mettapedia.Combinatorics.WitnessRigidity.CubePriceOptimal

/-!
# One extra forced zero gives a second optimality criterion
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CubePrice
open Finset IntervalBoxes
open scoped Classical

variable {U B : Type*} [Fintype U] [DecidableEq U] [Fintype B]

def Sharp (r : ℕ) (c : Cube U) :=
  free c = zeros c + r ∨ zeros c + r = free c + 2

theorem second (k : ℤ) (c : ℕ) : value k (c+2) c = k^(c+2) := by
  induction c with
  | zero => norm_num [value,point]
  | succ c ih =>
    rw [show (c+1)+2 = (c+2)+1 by omega,pair,ih,pow_succ' k (c+2)]

omit [DecidableEq U] in
theorem equality {r : ℕ} (k : ℤ) {c : Cube U} (h : Sharp r c) :
    measure k r c = k^r * k^(zeros c) := by
  rw [measure,mul_comm,← pow_add]
  rcases h with e|e
  · rw [e,balanced]
  rw [e,second]

theorem lower_bound {k : ℕ} (size : 2 ≤ k) (r : ℕ) {F : (U → Bool) → Prop}
    {C : B → Cube U} (h : DisjointCover F C) :
    integral k r F ≤ (k:ℤ)^r * price C k := by
  rw [identity _ _ h,polynomial]
  push_cast
  rw [mul_sum]
  apply sum_le_sum
  intro b _
  rw [mul_comm,← pow_add]
  exact bound (by exact_mod_cast size) _ _

theorem exact_value (k : ℕ) {r : ℕ} {F : (U → Bool) → Prop}
    {C : B → Cube U} (h : DisjointCover F C) (a : ∀ b, Sharp r (C b)) :
    integral k r F = (k:ℤ)^r * price C k := by
  rw [identity _ _ h,polynomial]
  push_cast
  rw [mul_sum]
  exact sum_congr rfl fun b _ => equality _ (a b)

theorem shifted {k : ℕ} (size : 2 ≤ k) {r : ℕ} {F : (U → Bool) → Prop}
    {C : B → Cube U} (h : DisjointCover F C) (a : ∀ b, Sharp r (C b)) :
    IsLeast {q | BlockLift.Weighted F k q} (price C k) := by
  refine ⟨BlockLift.relabel h le_rfl,?_⟩
  rintro q ⟨m,D,d,p⟩
  have t := lower_bound size r d
  rw [exact_value k h a] at t
  have pos : 0 < (k:ℤ)^r := pow_pos (by omega) _
  exact (Int.ofNat_le.mp (le_of_mul_le_mul_left t pos)).trans p

theorem four_optimal (s : ℕ) (size : 2 ≤ s) :
    IsLeast {n | BlockLift.Weighted (any (U := Fin 4)) s n} (2*s^2+3*s+1) := by
  rw [← four_price]
  apply shifted size (r := 1) four_ok
  unfold Sharp free zeros
  decide +kernel

end Mettapedia.Combinatorics.WitnessRigidity.CubePrice
