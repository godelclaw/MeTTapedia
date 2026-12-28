import MettapediaFourColor.LocalPortMomentMass
import MettapediaFourColor.LocalPortJoint

/-!
# Moving a boundary position one edge into the exterior
-/
namespace FourColor.Augment.Local.Port.Dual.RimStep
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {k : ℕ} [NeZero k]
  {j : Fin k} {z : Fin k → W} {t : W} {P : Word k → Prop}

/-- Replace a single entry. The index set and its orientation stay fixed. -/
def put {α : Type} (j : Fin k) (v : α) (w : Fin k → α) := fun i =>
  if i = j then v else w i

/-- Keep the vertex set so that an exterior field can be restricted
without changing coordinates. -/
def remove (H : SimpleGraph W) (x : W) := Moment.erase H (· = x)

/-- Only the moved vertex must have a unique occurrence on the old rim.
Its replacement may already occur elsewhere on that rim. -/
structure Site (H : SimpleGraph W) (z : Fin k → W) (j : Fin k) (t : W) : Prop where
  unique : ∀ i, z i = z j → i = j
  edge : H.Adj (z j) t

/-- Separation survives the move. Pull a test labelling back by giving the
moved vertex the label at its replacement. Every separating bit must then
agree along the joining edge, even if the labels are not a colouring. -/
theorem Site.move (step : Site H z j t) (cut : Divides H z) :
    Divides (remove H (z j)) (put j t z) := by
  intro p a i turn
  let f (v : W) := if v = z j then t else v
  have eq : f ∘ z = put j t z := by
    funext l
    by_cases h : l = j
    · simp [f,put,h]
    simp [f,put,h,mt (step.unique l) h]
  have read : (p ∘ f) ∘ z = p ∘ put j t z := by rw [← eq]; rfl
  obtain ⟨l,ne,jump,b,same,between⟩ := cut (p ∘ f) a i (read.symm ▸ turn)
  refine ⟨l,ne,read ▸ jump,b,?_,?_⟩
  · intro x y xy bit
    apply same xy.2.2
    simpa [f,xy.1,xy.2.1] using bit
  have fixed : b (z j) = b t := same step.edge (by simp [f,step.edge.ne.symm])
  intro m
  by_cases u : m = j
  · subst m
    simpa [put,fixed] using between j
  simpa [put,u] using between m

theorem restrict (hp : Vertex.Proper H p) (x : W) : Vertex.Proper (remove H x) p :=
  fun _ _ e => hp e.2.2

end
end FourColor.Augment.Local.Port.Dual.RimStep
