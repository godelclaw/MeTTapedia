import MettapediaFourColor.FiveBandPalette
import MettapediaFourColor.TriangleFrontLocality

/-!
# Reading a common colour field on the actual five-column sphere
-/

namespace FourColor.FiveCylinderPalette
open CylinderDarts FiveCylinder FiveBandPalette
open Mettapedia.GraphTheory.FourColor GoertzelV24FaceDualConnectedness
noncomputable section
set_option backward.isDefEq.respectTransparency false

abbrev V (k : ℕ) := Vertex k Column
abbrev G (k : ℕ) := rotationPrimalGraph (R k)
variable {k : ℕ}

def row (c : V k → Fin 4) (r : Row k) : Word := fun i => c (.inl (r,i))
def weight (c : V k → Fin 4) : ℕ := ∑ x, unitCost (c x)
def Fits (c : V k → Fin 4) : Prop :=
  cap (c (.inr false)) (row c 0) ∧ cap (c (.inr true)) (row c (Fin.last (k+1))) ∧
  ∀ r : Band k, joins (row c (lower r)) (row c (upper r))

private theorem contact (C : (G k).Coloring (Fin 4)) (d : Dart k Column) :
    C (source k cycle d) ≠ C (source k cycle (face k d)) := by
  apply C.valid
  exact ⟨d,rfl,reverse_source_target k cycle d⟩

theorem fits (C : (G k).Coloring (Fin 4)) : Fits (k := k) C := by
  refine ⟨fun i => contact C ((.inl false,0),i), fun i => ?_, fun r => ?_⟩
  · exact (contact C ((.inl true,2),i)).symm
  · refine ⟨fun i => ?_,fun i => ?_,fun i => ⟨?_,?_⟩⟩
    · rw [← cycle_apply]; exact (contact C ((.inr (false,r),0),i)).symm
    · rw [← cycle_apply]; exact contact C ((.inr (true,r),1),i)
    · exact (contact C ((.inr (false,r),1),i)).symm
    · rw [← cycle_apply]; exact (contact C ((.inr (true,r),0),i)).symm

def assemble (c : V k → Fin 4) (h : Fits c) : (G k).Coloring (Fin 4) := by
  refine .mk c ?_
  rintro x y ⟨d,rfl,rfl⟩
  change c (source k cycle d) ≠ c (source k cycle (flip k cycle d))
  rw [reverse_source_target]
  rcases d with ⟨⟨kind,p⟩,i⟩
  rcases kind with side | ⟨side,r⟩
  · have top := (h.2.2 0).1
    have bot := (h.2.2 (Fin.last k)).2.1
    rw [lower_zero] at top
    rw [upper_last] at bot
    cases side <;> fin_cases p
    · exact h.1 i
    · change row c 0 i ≠ row c 0 (cycle i)
      rw [cycle_apply]; exact top i
    · exact (h.1 (cycle i)).symm
    · exact h.2.1 (cycle i)
    · change row c _ (cycle i) ≠ row c _ i
      rw [cycle_apply]; exact (bot i).symm
    · exact (h.2.1 i).symm
  · obtain ⟨lo,hi,across⟩ := h.2.2 r
    simp only [rim,row] at lo hi
    simp only [row] at across
    cases side <;> fin_cases p <;> simp only [source,face,cycle_apply]
    · exact (lo i).symm
    · exact (across i).1.symm
    · exact (across i).2
    · exact (across i).2.symm
    · exact hi i
    · exact (across (i+1)).1

theorem split_weight (c : V k → Fin 4) :
    weight c = (∑ r, cost (row c r)) + (unitCost (c (.inr false)) + unitCost (c (.inr true))) := by
  simp only [weight,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_bool,cost,row]
  ac_rfl

end
end FourColor.FiveCylinderPalette
