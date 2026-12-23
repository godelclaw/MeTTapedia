import Mettapedia.Combinatorics.WitnessRigidity.BatchRepairHalf
import Mettapedia.Combinatorics.WitnessRigidity.BatchRepairReflection
import Mettapedia.Combinatorics.WitnessRigidity.BatchRepairQuarter

/-!
# The sharp sweep when every label may be off by one
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.BatchRepair
open Finset PathRepair
open scoped Classical
variable {n k b i r d L : ℕ} {x y z : Clock}


theorem pivot (n : ℕ) : Tick (n+1) (delay finish) (mirror (delay finish)) := by
  refine ⟨0,Nat.zero_le _,rfl,?_⟩
  rintro (_|i) _ hi
  · contradiction
  exact (difference i).symm

theorem single (n : ℕ) : Sweep (n+1) 1 (2^n) 0 finish := by
  have h := forward (half n)
  have he := reflect h
  have ht := pivot n
  have hc : Batch (n+1) 1 (2^n) (delay finish) (mirror (delay finish)) :=
    ⟨halfway n,mirror_safe (halfway n),ht.ordered,ht.unit.trans_le
      (Nat.one_le_pow _ _ (by decide)),fun _ => ht.unit⟩
  rw [show mirror 0 = finish by ext i; simp [mirror]] at he
  exact (h.tail hc).trans he

theorem sweep (hr : 0 < r) (d : ℕ) : Sweep (2*r+d) r (2^(d+1)) 0 finish := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases h : r = 0
    · subst r
      rw [show 2*(0+1)+d = d+1+1 by omega]
      exact single _
    rw [show 2*(r+1)+d = 2*r+d+2 by omega]
    exact grow (ih (by omega)) (by omega) (by
      rw [pow_succ]
      have h' : 0 < 2^d := by positivity
      omega)

theorem odd (hr : 0 < r) : Sweep (2*r-1) r 2 0 finish := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases h : r = 0
    · subst r
      have hh := single 0
      rw [show 2^0 = (1:ℕ) by decide] at hh
      suffices ∀ x y, Sweep 1 1 1 x y → Sweep 1 1 2 x y from this _ _ hh
      intro x y he
      have hstep {a b} (h : Batch 1 1 1 a b) : Batch 1 1 2 a b :=
        { h with size := h.size.trans (by decide) }
      induction he with
      | single h => exact .single (hstep h)
      | tail _ h ih => exact ih.tail (hstep h)
    rw [show 2*(r+1)-1 = 2*r-1+2 by omega]
    exact grow (ih (by omega)) (by omega) le_rfl

end Mettapedia.Combinatorics.WitnessRigidity.BatchRepair
