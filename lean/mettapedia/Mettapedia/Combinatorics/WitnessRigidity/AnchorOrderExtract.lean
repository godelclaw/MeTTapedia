import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderCycle

/-!
# Removal of one simple cycle without changing balance
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
open Finset CrossRead AnchorGraph
open scoped Classical

noncomputable section

open scoped BigOperators

open Filter Topology SpokeFit PatternRate

variable {X Y K : Type*} {R : X → X → Prop} {c : X → X → ℝ} {a b n m : ℕ}


variable {I : Type*} {S T : Finset I} {x y : I → X}

theorem Balanced.rest (h : Balanced S x y) (ht : T ⊆ S) (he : Balanced T x y) :
    Balanced (S \ T) x y := by
  intro a
  have hh := h a
  have hl := he a
  simp only [card_filter] at hh hl ⊢
  rw [← sum_sdiff (f := fun i => if x i = a then 1 else 0) ht,
      ← sum_sdiff (f := fun i => if y i = a then 1 else 0) ht,hl] at hh
  exact Nat.add_right_cancel hh

theorem Balanced.source (h : Balanced S x y) (i : I) (hi : i ∈ S) : y i ∈ S.image x := by
  have hg : 0 < (S.filter (fun j => y j = y i)).card :=
    card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩
  rw [← h (y i)] at hg
  obtain ⟨j,hj⟩ := card_pos.mp hg
  exact mem_image.mpr ⟨j,mem_filter.mp hj⟩

theorem Balanced.take (h : Balanced S x y) (hn : S.Nonempty)
    (hm : ∀ i ∈ S, y i ≠ x i) (hr : ∀ i ∈ S, R (x i) (y i)) :
    ∃ (C : Cycle R) (T : Finset I), T ⊆ S ∧ T.Nonempty ∧ Balanced T x y ∧
      ∀ p : X → X → ℝ, ∑ i ∈ T, p (x i) (y i) = C.weight p := by
  obtain ⟨d,hd⟩ := hn
  have ex (a : X) : ∃ i, a ∈ S.image x → i ∈ S ∧ x i = a := by
    by_cases ha : a ∈ S.image x
    · obtain ⟨i,hi,he⟩ := mem_image.mp ha
      exact ⟨i,fun _ => ⟨hi,he⟩⟩
    exact ⟨d,fun he => (ha he).elim⟩
  choose f hf using ex
  have hg (a) (ha : a ∈ S.image x) := h.source _ (hf a ha).1
  have he (a) (ha : a ∈ S.image x) : y (f a) ≠ a := by
    exact (hm _ (hf a ha).1).trans_eq (hf a ha).2
  have hl (a) (ha : a ∈ S.image x) : R a (y (f a)) := by
    simpa only [(hf a ha).2] using hr _ (hf a ha).1
  obtain ⟨C,hs,eq⟩ := choose_cycle (Nonempty.image ⟨d,hd⟩ x) (y ∘ f) hg he hl
  let j : ↥C.nodes → I := fun i => f i
  have hx (a : ↥C.nodes) : x (j a) = a.val := (hf _ (hs a.property)).2
  have hy (a : ↥C.nodes) : y (j a) = (C.step a).val := (eq a).symm
  have hi : Function.Injective j := by
    intro a b hab
    exact Subtype.ext ((hx a).symm.trans ((congrArg x hab).trans (hx b)))
  have ht : univ.image j ⊆ S := image_subset_iff.mpr fun i _ => (hf _ (hs i.property)).1
  obtain ⟨z,hz⟩ := C.alive
  refine ⟨C,univ.image j,ht,⟨_,mem_image_of_mem j (mem_univ ⟨z,hz⟩)⟩,?_,?_⟩
  · intro a
    rw [card_filter,card_filter,sum_image hi.injOn,sum_image hi.injOn]
    simp only [hx,hy]
    exact (Equiv.sum_comp C.step fun b => if b.val = a then 1 else 0).symm
  intro p
  rw [sum_image hi.injOn]
  simp only [hx,hy,Cycle.weight]
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
