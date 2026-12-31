import MettapediaFourColor.ShoreVisit
import MettapediaFourColor.ShoreBoth

/-!
# The exact gluing criterion along a common rim
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.RingCut
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open Region SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
variable {W : Type} {H : SimpleGraph W} {R : Data H}
  {A B : Set W} {x y u v : W} {k : ℕ} [NeZero k] {z : Fin k → W}

theorem Fence.glue (s : Fence H A B z) {w : RimWord.Word k}
    (a : Visits (erase H (· ∈ B)) z w) (b : Visits (erase H (· ∈ A)) z w) :
    ∃ c, Vertex.Proper H c := by
  obtain ⟨p,h,f⟩ := a
  obtain ⟨q,g,t⟩ := b
  let c x := if x ∈ B then q x else p x
  have keep {x} (u : x ∉ B) : c x = p x := ite_eq_right u
  have other {x} (u : x ∉ A) : c x = q x := by
    by_cases v : x ∈ B
    · exact ite_eq_left v
    obtain ⟨i,rfl⟩ := s.all _ u v
    exact (keep v).trans (congrFun (f.trans t.symm) i)
  refine ⟨c,?_⟩
  intro x y e
  by_cases m : x ∈ B
  · have l := Set.disjoint_left.mp s.apart.symm m
    have r := fun k => s.cut k m e.symm
    rw [other l,other r]
    exact g ⟨l,r,e⟩
  by_cases n : y ∈ B
  · have l := fun k => s.cut k n e
    have r := Set.disjoint_left.mp s.apart.symm n
    rw [other l,other r]
    exact g ⟨l,r,e⟩
  rw [keep m,keep n]
  exact h ⟨m,n,e⟩

theorem Fence.iff_common (s : Fence H A B z) :
    (∃ c, Vertex.Proper H c) ↔
      ∃ w, Visits (erase H (· ∈ B)) z w ∧ Visits (erase H (· ∈ A)) z w := by
  constructor
  · rintro ⟨c,h⟩
    exact ⟨c ∘ z,⟨c,fun _ _ e => h e.2.2,rfl⟩,c,fun _ _ e => h e.2.2,rfl⟩
  rintro ⟨_,u,v⟩
  exact s.glue u v

end
end FourColor.Augment.Local.Port.Dual.Moment.RingCut
