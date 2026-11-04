import MettapediaFourColor.FiniteAntiprism

/-!
# Unbounded simultaneous reductions on even capped antiprisms

At rim length 2k+6 the geometric rule supplies k+3 centres. One shared
Eulerian output loses exactly 6(k+3) actual darts.
-/

namespace FourColor.FiniteAntiprism

open Mettapedia.GraphTheory.FourColor AntiprismDarts FanHoleBatch

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

def selectedEquiv (k : ℕ) : Fin (k+3) ≃ Selected (mark (2*k+1)) where
  toFun j := ⟨⟨2*j.val,by have bound := j.isLt; omega⟩,by simp [mark]⟩
  invFun i := ⟨i.val.val / 2,by have bound := i.val.isLt; omega⟩
  left_inv j := by apply Fin.ext; simp
  right_inv i := by
    apply Subtype.ext
    apply Fin.ext
    change 2 * (i.val.val / 2) = i.val.val
    have parity : i.val.val % 2 ≠ 1 := by simpa [mark] using i.property
    omega

theorem selected_count (k : ℕ) : Fintype.card (Selected (mark (2*k+1))) = k+3 := by
  rw [← Fintype.card_congr (selectedEquiv k),Fintype.card_fin]

theorem supplied_exact_reduction (k : ℕ) :
    ∃ out : Output (system (2*k+1)) (sites k),
      Fintype.card out.rotation.D = 18*k+54 ∧
      Fintype.card out.rotation.D + 6*(k+3) = Fintype.card (system (2*k+1)).D := by
  obtain ⟨out⟩ := supplied_output k
  have reduction := out.darts
  change Fintype.card out.rotation.D +
    6 * Fintype.card (Selected (mark (2*k+1))) = _ at reduction
  rw [selected_count] at reduction
  have original : Fintype.card (system (2*k+1)).D = 12*((2*k+1)+5) := by
    change Fintype.card (Fin 12 × Fin ((2*k+1)+5)) = _
    simp
  exact ⟨out,by omega,reduction⟩

theorem unbounded_simultaneous_supply (bound : ℕ) : ∃ k,
    bound < Fintype.card (Selected (mark (2*k+1))) ∧
      Nonempty (Output (system (2*k+1)) (sites k)) := by
  refine ⟨bound,?_,supplied_output bound⟩
  rw [selected_count]
  omega

end
end FourColor.FiniteAntiprism
