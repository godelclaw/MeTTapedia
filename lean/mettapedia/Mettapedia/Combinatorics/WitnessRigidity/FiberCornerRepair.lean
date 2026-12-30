import Mettapedia.Combinatorics.WitnessRigidity.FiberCornerPeriods

/-!
# The periods of a reserve permit simultaneous changes on discarded sites
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FiberCorner
open Finset CrossRead SkipLaw SkipTrace PercentRead FiberMonitor FiberReserve
open scoped Classical

noncomputable section


variable {I B V : Type} [Fintype I] [AddCancelCommMonoid V]
variable {v : I → V} {s : V} {x y z p q : Bits I} {S T U : Finset I} {i j : I}
variable {d : B → Block I} {a c : B} {G : I → I → Prop}

def FreeAt (v : I → V) (S : Finset I) (i : I) := Same (forms v S) (v i) 0

theorem mono (v : I → V) (h : S ⊆ T) : forms v S ⊆ forms v T := by
  intro b hb
  obtain ⟨x,rfl⟩ := mem_forms.mp hb
  let y (i : I) := if i ∈ S then x i else false
  refine mem_forms.mpr ⟨y,?_⟩
  rw [← sdiff_union_of_subset h,tally_add v y sdiff_disjoint,
    show tally v (T \ S) y = 0 by
      exact sum_eq_zero fun i hi => by simp [y,(mem_sdiff.mp hi).2],zero_add]
  exact tally_congr _ fun i hi => ite_eq_left hi

theorem discarded (hst : S ⊆ T) (he : forms v S = forms v T) (hi : i ∈ T)
    (hs : i ∉ S) : FreeAt v S i := by
  apply period
  intro b hb
  have hh := mono v (insert_subset hi hst)
  rw [new_forms v hs,← he] at hh
  exact hh (mem_union_right _ (mem_image_of_mem _ hb))

theorem FreeAt.change (h : FreeAt v S i) (x y : Bool) :
    Same (forms v S) (if x then v i else 0) (if y then v i else 0) := by
  cases x <;> cases y
  · exact Same.refl _ _
  · exact Same.symm h
  · exact h
  · exact Same.refl _ _

theorem repair (hx : cell v s x)
    (h : Same (forms v S) (tally v Sᶜ x) (tally v Sᶜ y)) :
    ∃ z, cell v s z ∧ ∀ i ∉ S, z i = y i := by
  obtain ⟨b,hb,he⟩ := h.get (mem_forms.mpr ⟨x,rfl⟩ : tally v S x ∈ forms v S)
  obtain ⟨u,rfl⟩ := mem_forms.mp hb
  let z (i : I) := if i ∈ S then u i else y i
  refine ⟨z,?_,fun i hi => ite_eq_right hi⟩
  change tally v univ z = s
  rw [tally_total v z S,tally_congr v (x := z) (y := y) (U := Sᶜ)
    (fun _ hi => ite_eq_right (mem_compl.mp hi)),
    tally_congr v (x := z) (y := u) (U := S) (fun _ hi => ite_eq_left hi),
    he,← tally_total]
  exact hx

theorem unchanged (hx : cell v s x)
    (h : ∀ i ∉ S, ¬ FreeAt v S i → x i = y i) :
    ∃ z, cell v s z ∧ ∀ i ∉ S, z i = y i := by
  refine repair hx (Same.sum fun i hi => ?_)
  by_cases hu : FreeAt v S i
  · exact hu.change _ _
  rw [h i (mem_compl.mp hi) hu]

end

end Mettapedia.Combinatorics.WitnessRigidity.FiberCorner
