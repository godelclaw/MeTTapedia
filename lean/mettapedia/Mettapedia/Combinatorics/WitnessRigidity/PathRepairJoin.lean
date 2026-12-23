import Mettapedia.Combinatorics.WitnessRigidity.PathRepairLift

/-!
# Matching the four boundaries
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.PathRepair
open Finset
open scoped Classical
variable {n b i : ℕ} {x y z : Clock}


theorem left_end : quarter 0 0 = 0 := by
  funext i
  rcases i with _|_|i
  · rfl
  · rfl
  simp [quarter,node]

theorem right_end : quarter 3 finish = finish := by
  funext i
  rcases i with _|_|i
  · rfl
  · rfl
  change (2:ℤ)^i + 3*2^i = 2^(i+2)
  rw [pow_add]
  ring

theorem boundary (j : ℤ) (i : ℕ) :
    quarter j finish (i+2) = quarter (j+1) 0 (i+2) := by
  simp only [quarter,node,finish,Pi.zero_apply]
  ring

theorem first_join : quarter 0 finish = quarter 1 0 := by
  funext i
  rcases i with _|_|i
  · rfl
  · rfl
  exact boundary 0 i

theorem last_join : quarter 2 finish = quarter 3 0 := by
  funext i
  rcases i with _|_|i
  · rfl
  · rfl
  exact boundary 2 i

theorem center (n : ℕ) :
    Advance (n+2) (radius n+1+1) (quarter 1 finish) (quarter 2 0) := by
  have hx : Safe n (radius n+1) finish := by
    refine ⟨(clean n).2.trans_le (Nat.zero_le _),fun i _ => ?_,by decide⟩
    simp [drift,finish,pow_succ,mul_comm]
  have hy : Safe n (radius n+1) 0 := by
    refine ⟨(clean n).1.trans_le (Nat.zero_le _),fun i _ => ?_,by decide⟩
    simp [drift]
  refine ⟨standard hx (by decide) (by decide),standard hy (by decide) (by decide),
    ⟨0,Nat.zero_le _,rfl,?_⟩,?_⟩
  · rintro (_|_|i) _ hi
    · contradiction
    · rfl
    exact boundary 1 i
  intro _
  unfold quarter
  rw [node_bill,node_bill,(clean n).2,(clean n).1]
  decide

end Mettapedia.Combinatorics.WitnessRigidity.PathRepair
