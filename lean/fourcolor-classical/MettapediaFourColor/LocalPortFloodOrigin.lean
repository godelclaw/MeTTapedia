import MettapediaFourColor.LocalPortFloodFifth

/-!
# A cyclic change of origin preserves actual component separators
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Flood
open FourColor.Augment.Local.Port.Dual RimWord FourColor.Augment.Local.Port.Dual.PlanarCuts
attribute [local instance] Classical.propDecidable
variable {W : Type} {H J : SimpleGraph W} {p q : W → Ink}

variable {k : ℕ} [NeZero k] {z : Fin k → W}

theorem shift_divides (h : Divides H z) (s : Fin k) :
    Divides H (fun x => z (x + s)) := by
  intro p a i step
  have move (t : Fin k) : Turn (p ∘ fun x => z (x + s)) a t ↔ Turn (p ∘ z) a (t+s) := by
    simp only [Turn,Function.comp_apply,add_right_comm t 1 s]
  obtain ⟨j,ne,y,b,flat,read⟩ := h p a (i+s) ((move i).mp step)
  let r := j - s
  have eq : r + s = j := sub_add_cancel _ _
  have ir : i ≠ r := fun f => ne (by rw [f,eq])
  refine ⟨r,ir.symm,(move r).mpr (by rw [eq]; exact y),fun v => b v - b (z s),
    fun _ _ e same => congrArg (· - b (z s)) (flat e same),?_⟩
  apply toggle (b := fun l => b (z (l+s)) - b (z s)) ir (by simp)
  intro x
  rw [ne_eq,sub_left_inj,←ne_eq,add_right_comm x 1 s]
  rw [(show ∀ u v : F2, u ≠ v ↔ ¬ (u ≠ 0 ↔ v ≠ 0) by decide +kernel) _ _,
    read,read,between_step ne.symm,← eq,add_left_inj,add_left_inj]

end Flood

end
end FourColor.Augment.Local.Port.Height
