import MettapediaFourColor.StraightSecond

/-!
# Changing the split after one compulsory component exchange
-/
namespace FourColor.Augment.Local.Straight
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

open FourColor.Augment.Local.Port
attribute [local instance] Classical.propDecidable
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {V : Type} {H : SimpleGraph V} {p q : V → Ink} {d : Ink}

namespace Window
variable {s : Window H}

theorem pivot_back (ok : Vertex.Proper H p) (e : s.Paired p) (a : s.Aligned p)
    (apart : s.Apart p) (back : s.Back p) : s.Back (s.pivot p) := by
  obtain ⟨_,u,_,w⟩ := pivot_values ok e a apart
  unfold Back
  rw [u,w]
  have same := perform_graph (d := p s.u + p s.w) ok [s.v]
  change Vertex.chains H (s.pivot p) _ = Vertex.chains H p _ at same
  rwa [same]

/-- The second split may be chosen freely, and used any number
of times. A single path in the *new* colouring decides existence. -/
theorem pivot_iff (ok : Vertex.Proper H p) (e : s.Paired p) (a : s.Aligned p)
    (apart : s.Apart p) (back : s.Back p) :
    s.Rescue (s.pivot p) ↔ ¬ s.Joined (s.pivot p) := by
  have good : Vertex.Proper H (s.pivot p) := Vertex.flip_proper ok
  have cross := (pivot_values ok e a apart).1
  constructor
  · rintro ⟨d,r,nz,route,fill⟩ path
    obtain ⟨valid,shift⟩ := walk good route
    exact crossed_obstruction good cross path (pivot_back ok e a apart back) valid shift nz fill
  intro miss
  refine ⟨_,_,?_,.single ⟨s.z,rfl⟩,finish_crossed good cross miss⟩
  apply (ink_zero _ _).not.mpr
  rw [cross.1,← cross.2.2.1]
  exact (good s.bk).symm

theorem pivot_repair (ok : Vertex.Proper H p) (e : s.Paired p) (a : s.Aligned p)
    (apart : s.Apart p) (miss : ¬ s.Joined (s.pivot p)) :
    ∃ r f, Vertex.Step H p r ∧ Vertex.Step H r f ∧ Vertex.Proper H f ∧ s.Fill f := by
  have good : Vertex.Proper H (s.pivot p) := Vertex.flip_proper ok
  have cross := (pivot_values ok e a apart).1
  exact ⟨_,_,pivot_step ok s,finish_step good cross,Vertex.flip_proper good,
    finish_crossed good cross miss⟩

end Window

end
end FourColor.Augment.Local.Straight
