import MettapediaFourColor.NativeFaceSidePlanarity

/-!
# The actual outside face of a two-edge facial shore is a digon

The two retained opposite darts are permuted without a fixed point.
Thus they form one two-cycle. Every selected source face remains a
triangle. The first-return rotation retains actual edge occurrences.
-/
namespace FourColor.NativeFaceSideTwo

open SimpleGraph Equiv Equiv.Perm Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open EulerianSphere NativeFaceSideRotation

noncomputable section
attribute [local instance] Classical.propDecidable

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (side : OrbitFace R → Prop) (cut : Finset E)
  (separates : Cut R side cut) (geometry : Geometry R)

include separates geometry in
theorem opposite_two (two : cut.card = 2) (x : Dart R side)
    (outside : ¬ side (dartOrbitFace R x.val)) : facial R side (facial R side x) = x := by
  let f := facial R side
  let o := opposite R side
  have first : x ∈ o := Finset.mem_filter.mpr ⟨Finset.mem_univ _,outside⟩
  have next : f x ∈ o := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    opposite_forward R side geometry x outside⟩
  have different := face_ne R side x
  have count : o.card = 2 := (opposite_card R side cut separates).trans two
  have span : ({x,f x} : Finset (Dart R side)) = o := by
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.insert_subset first (Finset.singleton_subset_iff.mpr next)
    · rw [Finset.card_pair different.symm,count]
  have last : f (f x) ∈ o := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    opposite_forward R side geometry (f x) (Finset.mem_filter.mp next).2⟩
  rw [← span,Finset.mem_insert,Finset.mem_singleton] at last
  exact last.resolve_right (fun equal => different (f.injective equal))

include separates geometry in
theorem two_or_three (two : cut.card = 2) (x : Dart R side) :
    facial R side (facial R side x) = x ∨ facial R side (facial R side (facial R side x)) = x := by
  by_cases inside : side (dartOrbitFace R x.val)
  · exact Or.inr (true_period R side geometry x inside)
  · exact Or.inl (opposite_two R side cut separates geometry two x inside)

end
end FourColor.NativeFaceSideTwo
