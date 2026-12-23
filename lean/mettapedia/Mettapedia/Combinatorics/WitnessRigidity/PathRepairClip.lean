import Mettapedia.Combinatorics.WitnessRigidity.PathRepairCapacity
import Mettapedia.Combinatorics.WitnessRigidity.PathRepairIsometry

/-!
# Positive parts contract both edit cost and individual discrepancies
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.PathRepair
open Finset
open scoped Classical
open JointTest LayerTransport DiagonalRepair ObservationLaw
variable {n m k b h : ℕ} {u v : DiagonalRepair.State n} {x y : Clock}


def clip (x : Clock) : Clock := fun i => max 0 (x i)

theorem shrink (n : ℕ) (x y : Clock) : distance₁ n (clip x) (clip y) ≤ distance₁ n x y := by
  refine sum_le_sum fun l _ => ?_
  unfold clip
  omega

theorem contract (hk : 0 < k) (hx : Encodes (entries n*k) u x)
    (hy : Encodes (entries n*k) v y) :
    cost (entries n*k) (realize n k (clip x)) (realize n k (clip y)) ≤
      cost (entries n*k) u v := by
  rw [isometry n hk]
  apply le_trans _ (cost_bound hx hy)
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (shrink n x y)) (by norm_num)

theorem closer (hk : 0 < k) (hx : Encodes (entries n*k) u x) (z : Label n) :
    discrepancy (entries n*k) (realize n k (clip x)) z ≤ discrepancy (entries n*k) u z := by
  have he := reads n hk (clip x)
  rcases z with ⟨i,a⟩|⟨l,t⟩
  · rw [he.gap,hx.gap]
    apply Nat.cast_le.mpr
    unfold drift clip
    omega
  rw [he.ends,hx.ends]

theorem cap (k : ℕ) (l : Level n) (a : Bool) (t : Fin 3) :
    supply k a (l,a,t) = full k l.val := by
  by_cases hl : l = 0
  · subst l; simp [supply,full,finish]
  simp [supply,hl]

theorem inside (hu : Feasible k u) (hx : Encodes (entries n*k) u x) : Inside n k (clip x) := by
  intro i hi
  refine ⟨le_max_left ..,max_le (by unfold full finish; positivity) ?_⟩
  let l : Level n := ⟨i,Nat.lt_succ_of_le hi⟩
  have hh : change u.1 u.2 l false 0 ≤ source n false (l,false,0) :=
    (sub_le_self _ (hu.right _).1).trans (hu.left _).2
  have he := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (entries n*k) (α := ℝ))
  rw [hx,source_size,cap] at he
  change (x i:ℝ) ≤ full k i at he
  exact_mod_cast he

end Mettapedia.Combinatorics.WitnessRigidity.PathRepair
