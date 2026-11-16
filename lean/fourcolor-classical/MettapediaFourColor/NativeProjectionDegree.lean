import MettapediaFourColor.EulerianSphere

/-!
# Missing original incidences lower actual native degree

An injective projection of a native vertex star into an original graph
star bounds its degree by the number of surviving original darts. If two
distinct outgoing darts are excluded, the native degree drops by at least
two. Parallel edges in the native map are still counted separately.
-/
namespace FourColor.NativeProjectionDegree

open SimpleGraph Mettapedia.GraphTheory.FourColor

noncomputable section
attribute [local instance] Classical.propDecidable

variable {V W E : Type*} [Finite V]
  [Fintype W] [DecidableEq W] [Fintype E] [DecidableEq E]
  (G : SimpleGraph V) [G.LocallyFinite]
  (R : RotationSystem W E) (point : R.D) (u : V) (projection : R.D → G.Dart)

theorem degree_le (injective : Function.Injective projection)
    (based : ∀ d, R.vertOf d = R.vertOf point → (projection d).fst = u) :
    EulerianSphere.degree R (R.vertOf point) ≤ G.degree u := by
  classical
  let : Fintype V := Fintype.ofFinite _
  have bound : (R.dartsAt (R.vertOf point)).card ≤
      (Finset.univ.filter fun d : G.Dart => d.fst = u).card := by
    apply Finset.card_le_card_of_injOn projection
    · intro d member
      change d ∈ R.dartsAt (R.vertOf point) at member
      have source : R.vertOf d = R.vertOf point := by
        simpa only [RotationSystem.dartsAt,Finset.mem_filter,Finset.mem_univ,true_and] using member
      change projection d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = u)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,based d source⟩
    · intro d _ e _ same
      exact injective same
  rw [G.dart_fst_fiber_card_eq_degree] at bound
  exact bound.trans (le_of_eq (G.degree_instance_independent u _ _))

theorem two_missing (injective : Function.Injective projection)
    (based : ∀ d, R.vertOf d = R.vertOf point → (projection d).fst = u)
    (a b : G.Dart) (first : a.fst = u) (second : b.fst = u) (distinct : a ≠ b)
    (missing_first : ∀ d, projection d ≠ a) (missing_second : ∀ d, projection d ≠ b) :
    EulerianSphere.degree R (R.vertOf point) + 2 ≤ G.degree u := by
  classical
  let : Fintype V := Fintype.ofFinite _
  let oldStar : Finset G.Dart := Finset.univ.filter fun d => d.fst = u
  let kept := (oldStar.erase a).erase b
  have bound : (R.dartsAt (R.vertOf point)).card ≤ kept.card := by
    apply Finset.card_le_card_of_injOn projection
    · intro d member
      change d ∈ R.dartsAt (R.vertOf point) at member
      have source : R.vertOf d = R.vertOf point := by
        simpa only [RotationSystem.dartsAt,Finset.mem_filter,Finset.mem_univ,true_and] using member
      change projection d ∈ kept
      simp only [kept,oldStar,Finset.mem_erase,Finset.mem_filter,Finset.mem_univ,true_and]
      exact ⟨missing_second d,missing_first d,based d source⟩
    · intro d _ e _ same
      exact injective same
  have first_member : a ∈ oldStar := by simp only [oldStar,Finset.mem_filter,
    Finset.mem_univ,true_and,first]
  have second_member : b ∈ oldStar.erase a := by
    simp only [oldStar,Finset.mem_erase,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨distinct.symm,second⟩
  have erase_first := Finset.card_erase_add_one first_member
  have erase_second := Finset.card_erase_add_one second_member
  have old_count : oldStar.card = G.degree u := by
    change (Finset.univ.filter fun d : G.Dart => d.fst = u).card = G.degree u
    rw [G.dart_fst_fiber_card_eq_degree]
    exact G.degree_instance_independent u _ _
  change kept.card + 1 = _ at erase_second
  change EulerianSphere.degree R (R.vertOf point) ≤ kept.card at bound
  omega

end
end FourColor.NativeProjectionDegree
