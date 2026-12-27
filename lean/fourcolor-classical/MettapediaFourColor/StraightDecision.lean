import MettapediaFourColor.StraightSealed

/-!
# An exact test for exchanges using one split of the palette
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

def Rescue (s : Window H) (p : V → Ink) :=
  ∃ (d : Ink) (q : V → Ink), d ≠ 0 ∧ Walk H p q d ∧ s.Fill q

theorem quick_iff (ok : Vertex.Proper H p) (e : s.Paired p) :
    s.Quick p ↔ s.Rescue p := by
  constructor
  · rintro (f|⟨d,nz,t,_,f⟩)
    · exact ⟨(0,1),p,by decide,.refl,f⟩
    exact ⟨d,_,nz,.single ⟨t,rfl⟩,f⟩
  rintro ⟨d,q,nz,route,f⟩
  have final := walk ok route
  exact quick_of_within ok e final.1 final.2 nz f

theorem aligned_test (ok : Vertex.Proper H p) (e : s.Paired p) (a : s.Aligned p) :
    s.Rescue p ↔ ¬s.Links p := by
  constructor
  · rintro ⟨d,q,nz,route,f⟩ h
    have r := walk ok route
    exact sealed ok e a h r.1 r.2 nz f
  intro miss
  rw [← quick_iff ok e]
  exact Classical.byContradiction fun h => miss (links ok e a h)

/-- The three alternatives are measured on the original exterior.
The other orientation interchanges left and right throughout. -/
theorem decision (ok : Vertex.Proper H p) (e : s.Paired p) :
    ¬s.Rescue p ↔ (s.Aligned p ∧ s.Links p) ∨ (s.mirror.Aligned p ∧ s.mirror.Links p) := by
  constructor
  · intro no
    have miss : ¬s.Quick p := fun h => no ((quick_iff ok e).mp h)
    rcases obstruction ok e (fun h => miss (.inl h)) with a|a
    · exact .inl ⟨a,links ok e a miss⟩
    exact .inr ⟨a,links ok (mirror_paired e) a (fun h => miss (mirror_quick h))⟩
  rintro (⟨a,h⟩|⟨a,h⟩) yes
  · exact (aligned_test ok e a).mp yes h
  obtain ⟨d,q,nz,path,f⟩ := yes
  exact (aligned_test ok (mirror_paired e) a).mp ⟨d,q,nz,path,s.flip_fill.mpr f⟩ h

end Window

end
end FourColor.Augment.Local.Straight
