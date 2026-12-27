import MettapediaFourColor.StraightAxis

/-!
# An aligned hexagon yields an actual conflict at either end of its axis
-/
namespace FourColor.Augment.Local.Straight
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

open SimpleGraphDartRotation
open FourColor.Augment.Local.Port
attribute [local instance] Classical.propDecidable
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {V : Type} {G : SimpleGraph V} {n : ℕ}

open Port.Dual Port.Dual.Moment
variable {R : Data G} {h : V} {z : Fin 6 → V} {p : V → Ink}

namespace Axial

theorem only_once {w : RimWord.Word 6} (all : Moment.Full w) (a : Axes.Axis w 0) :
    ∀ j, w j = w 0 → j = 0 := by
  have law : ∀ a b c d : Ink, let p : RimWord.Word 6 := ![a,b,c,d,c,b]
      Moment.Full p → ∀ j, p j = p 0 → j = 0 := by decide +kernel
  have eq : ![w 0,w 1,w 2,w 3,w 2,w 1] = w := by
    funext j
    fin_cases j
    exacts [rfl,rfl,rfl,rfl,a.2,a.1]
  have k := law (w 0) (w 1) (w 2) (w 3)
  dsimp only at k
  rw [eq] at k
  exact k all

theorem mark (row : RimAt R h z) {i : Fin 6} (ok : Vertex.Proper (erase G (· = h)) p)
    (all : Moment.Full (p ∘ z)) (a : Axes.Axis (p ∘ z) i) :
    ∃ f, Defect G h (z i) f ∧ ∀ j, j ≠ h → f j = p j := by
  classical
  let r := fun j => z (j+i)
  have f : Moment.Full (p ∘ r) := by
    intro c
    obtain ⟨j,l⟩ := all c
    exact ⟨j-i,by simpa only [r,Function.comp_apply,sub_add_cancel] using l⟩
  have e : Axes.Axis (p ∘ r) 0 := by
    simpa only [Axes.Axis,r,Function.comp_apply,zero_add,add_comm i] using a
  have b := only_once f e
  have single : ∀ j, p (z j) = p (z i) → j = i := by
    intro j same
    have d := b (j-i) (by simpa only [r,Function.comp_apply,zero_add,sub_add_cancel] using same)
    exact sub_eq_zero.mp d
  refine ⟨Function.update p h (p (z i)),?_,fun _ neq => Function.update_of_ne neq _ _⟩
  exact (row.replace p i _).mpr ⟨ok,single,rfl⟩

end Axial

end
end FourColor.Augment.Local.Straight
