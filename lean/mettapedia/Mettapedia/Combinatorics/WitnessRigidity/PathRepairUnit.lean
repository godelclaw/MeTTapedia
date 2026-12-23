import Mettapedia.Combinatorics.WitnessRigidity.PathRepairMovement

/-!
# At most eleven edits can change at most one clock by one unit
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.PathRepair
open Finset
open scoped Classical
open JointTest LayerTransport DiagonalRepair ObservationLaw
variable {n m k b h : ℕ} {u v : DiagonalRepair.State n} {x y : Clock}


theorem adjacent (h : distance₁ n x y ≤ 1) : Near n x y := by
  by_cases he : ∀ i ≤ n, x i = y i
  · exact ⟨0,Nat.zero_le _,by rw [he 0 (Nat.zero_le _)]; simp,fun i hi _ => he i hi⟩
  push Not at he
  obtain ⟨i,hi,he⟩ := he
  let l : Level n := ⟨i,Nat.lt_succ_of_le hi⟩
  let f (z : Level n) := (y z.val - x z.val).natAbs
  have hh : (∑ z ∈ univ.erase l, f z) + (y i - x i).natAbs ≤ 1 :=
    (sum_erase_add _ f (mem_univ l)).trans_le h
  refine ⟨i,hi,by omega,?_⟩
  intro j hj hji
  let w : Level n := ⟨j,Nat.lt_succ_of_le hj⟩
  have hw : w ∈ univ.erase l :=
    mem_erase.mpr ⟨fun h => hji (congrArg Fin.val h),mem_univ w⟩
  have hw' : (y j - x j).natAbs ≤ ∑ z ∈ univ.erase l, f z :=
    single_le_sum (f := f) (fun _ _ => Nat.zero_le _) hw
  omega

theorem near_of_budget (hu : Encodes m u x) (hv : Encodes m v y)
    (hc : cost m u v < 12) : Near n x y := by
  apply adjacent
  have hh := (cost_bound hu hv).trans_lt hc
  by_contra! h
  have hl : (2:ℝ) ≤ distance₁ n x y := by exact_mod_cast h
  linarith

theorem Tick.unit (h : Tick n x y) : distance₁ n x y = 1 := by
  obtain ⟨i,hi,he,ha⟩ := h
  let l : Level n := ⟨i,Nat.lt_succ_of_le hi⟩
  rw [distance₁,sum_eq_single_of_mem l (mem_univ _)]
  · change (y i-x i).natAbs = 1
    omega
  intro j _ hj
  rw [ha j.val (Nat.le_of_lt_succ j.isLt) (fun h => hj (Fin.ext h))]
  simp

end Mettapedia.Combinatorics.WitnessRigidity.PathRepair
