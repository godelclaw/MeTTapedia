import Mettapedia.Combinatorics.WitnessRigidity.TwoPriceResidue

/-!
# Equality propagates to both factors and permits at most two unmarked sites
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TwoPrice
open Finset DynamicCover Profile ForestCut DistinctGraph MarkedLists MarkedTable MarkedWidth MarkedVolume Priced TaggedWitness
open scoped Classical

variable {V : Type} {E : V → V → Prop} {A s t : Finset V} {v : V}

def Estimate (u k z : ℕ) :=
  8 * 3^(u+k) ≤ H (2*u) * z ∧ (8 * 3^(u+k) = H (2*u) * z → u ≤ 2)

abbrev Good (u z : ℕ) := Estimate u 0 z

theorem positive (a : ℕ) : 0 < H a := lt_of_lt_of_le (by decide : 0 < H 0)
  (mono 0 a (Nat.zero_le _))

theorem tight_phase {u v : ℕ} (a : u ≤ 2) (b : v ≤ 2)
    (e : H (2*u) * H (2*v) = 8 * H (2*u+2*v)) : u+v ≤ 2 := by
  interval_cases u <;> interval_cases v <;> first | decide | exact absurd e (by decide)

theorem Estimate.grow {u v k l z w : ℕ}
    (a : Estimate u k z) (b : Estimate v l w) : Estimate (u+v) (k+l) (z*w) := by
  have p := Nat.mul_le_mul a.1 b.1
  have q := Nat.mul_le_mul_right (z*w) (compose (2*u) (2*v))
  have za : 0 < 8 * 3^(u+k) := by positivity
  have wb : 0 < 8 * 3^(v+l) := by positivity
  have pz : 0 < z := Nat.pos_of_mul_pos_left (za.trans_le a.1)
  have pw : 0 < w := Nat.pos_of_mul_pos_left (wb.trans_le b.1)
  have left : 8 * (8 * 3^(u+v+(k+l))) = (8 * 3^(u+k)) * (8 * 3^(v+l)) := by
    rw [show u+v+(k+l) = u+k+(v+l) by omega,pow_add _ (u+k)]
    ring
  have mid := mul_mul_mul_comm (H (2*u)) z (H (2*v)) w
  have right : 8 * H (2*u+2*v) * (z*w) = 8 * (H (2*(u+v)) * (z*w)) := by
    rw [mul_add,mul_assoc]
  constructor
  · exact Nat.le_of_mul_le_mul_left (left.trans_le ((p.trans_eq mid).trans (q.trans_eq right)))
      (by decide)
  intro eq
  have back := (right.trans ((congrArg (8 * ·) eq.symm).trans left)).le
  have rev := mid.trans_le (q.trans back)
  have ae : 8 * 3^(u+k) = H (2*u) * z := by
    refine le_antisymm a.1 ?_
    exact Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left _ b.1).trans rev) (by positivity)
  have be : 8 * 3^(v+l) = H (2*v) * w := by
    refine le_antisymm b.1 ?_
    exact Nat.le_of_mul_le_mul_left ((Nat.mul_le_mul_right _ a.1).trans rev) (by positivity)
  exact tight_phase (a.2 ae) (b.2 be) (Nat.eq_of_mul_eq_mul_right (Nat.mul_pos pz pw)
    (le_antisymm q (back.trans (p.trans_eq mid))))

theorem Estimate.larger {u k z w : ℕ} (a : Estimate u k z) (le : z ≤ w) :
    Estimate u k w := by
  have mid := Nat.mul_le_mul_left (H (2*u)) le
  exact ⟨a.1.trans mid,fun eq => a.2 (le_antisymm a.1 (mid.trans_eq eq.symm))⟩

end Mettapedia.Combinatorics.WitnessRigidity.TwoPrice
