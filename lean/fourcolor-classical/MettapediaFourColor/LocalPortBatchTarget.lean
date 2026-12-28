import MettapediaFourColor.LocalPortBatchClass

/-!
# A pair of directed rounds to a prescribed target
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
open Crown (ink)

namespace Batch
variable {W : Type} {G H : SimpleGraph W} {p q r : W → Ink} {d e : Ink} {b : W → F2}

def ToTarget (H : SimpleGraph W) (p q : W → Ink) (d e : Ink) :=
  ∃ t, Round H p t d ∧ Round H t q e

/-- Only the edges supported by both switches can conflict. -/
theorem target_iff (hp : Vertex.Proper H p) (hq : Vertex.Proper H q)
    (u : d ≠ 0) (v : e ≠ 0) (diff : d ≠ e) :
    ToTarget H p q d e ↔ Together H (cut d p) (cut e q) := by
  rw [transfer hp u v diff]
  constructor
  · rintro ⟨t,a,b⟩
    exact ⟨t,a,funext b.fixed⟩
  rintro ⟨t,a,b⟩
  exact ⟨t,a,(round_iff v).mpr ⟨a.last,hq,fun j => congrFun b j⟩⟩

theorem avoid (hp : Vertex.Proper H p) (hq : Vertex.Proper H q)
    (u : d ≠ 0) (v : e ≠ 0) (diff : d ≠ e) :
    ToTarget H p q d e ↔ ∀ ⦃x y⦄, H.Adj x y → p x + p y = d → q x + q y ≠ e := by
  rw [target_iff hp hq u v diff,reads hp u]
  have atEdge (x y : W) (h : H.Adj x y) :
      cut e q x ≠ cut e q y ↔ q x + q y ≠ e :=
    (show ∀ x y e : Ink, x ≠ y → e ≠ 0 → (bit e x ≠ bit e y ↔ x+y ≠ e)
      by decide +kernel) _ _ _ (hq h) v
  exact ⟨fun h x y a t => (atEdge x y a).mp (h ⟨a,t⟩),
    fun h x y a => (atEdge x y a.1).mpr (h a.1 a.2)⟩

/-- If all the edges selected by the first direction have the
same target difference, either of two last directions can be tried.
At least one must work. -/
theorem choose_last {f w : Ink} (hp : Vertex.Proper H p) (hq : Vertex.Proper H q)
    (u : d ≠ 0) (v : e ≠ 0) (z : f ≠ 0) (de : d ≠ e) (df : d ≠ f) (ef : e ≠ f)
    (mono : ∀ ⦃x y⦄, H.Adj x y → p x + p y = d → q x + q y = w) :
    ToTarget H p q d e ∨ ToTarget H p q d f := by
  by_cases a : w = e
  · exact .inr ((avoid hp hq u z df).mpr fun _ _ h t =>
      fun bad => ef (a.symm.trans ((mono h t).symm.trans bad)))
  exact .inl ((avoid hp hq u v de).mpr fun _ _ h t => fun bad => a ((mono h t).symm.trans bad))

end Batch
end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer
