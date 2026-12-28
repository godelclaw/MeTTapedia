import Mettapedia.Combinatorics.WitnessRigidity.SkipSparsePools

/-!
# Matching the pruned counts to actual skipped-star witnesses
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SkipSparse
open Finset CrossMass CrossRead SkipLaw SkipTrace SkipEdge SkipMask
open scoped Classical

variable {I B : Type*}

noncomputable section

variable {G : I → I → Prop} {A K T V W : Finset I} {p : I × I} {i j : I} {k : ℕ}
variable [Fintype I]
variable [Nonempty I]
variable {D : B → Finset I} {a c : B}
variable [Fintype B]
variable {x : Bits I} {d : B → Block I} {side : I → Bool} {t : Bool}

omit [Fintype B] in
theorem arm_facts (hi : i ∈ pruned G D K a c) :
    i ∈ centers G D K a ∧ i ∈ centers G D K c ∧ a ≠ c ∧
    first G (centers G D K c) (first G (D a) i) = i ∧
    first G (centers G D K a) (first G (D c) i) = i := by
  obtain ⟨hl,hr⟩ := mem_sdiff.mp hi
  obtain ⟨hu,hv,hn⟩ := candidate_iff.mp hl
  refine ⟨hu,hv,hn,?_,?_⟩
  · by_contra he
    exact hr (mem_union_right _ (mem_filter.mpr ⟨candidate_iff.mpr ⟨hv,hu,Ne.symm hn⟩,he⟩))
  · by_contra he
    exact hr (mem_union_left _ (mem_filter.mpr ⟨hl,he⟩))

omit [Fintype B] in
theorem arm_pairs {J : Type*} (hd : Apart D K) {f : J → I}
    (hi : Function.Injective f) (hf : ∀ j, f j ∈ pruned G D K a c) :
    Pairs (fun j => first G (D a) (f j)) (fun j => first G (D c) (f j)) := by
  have hh (j : J) := arm_facts (hf j)
  refine ⟨?_,?_,?_⟩
  · intro j k he
    exact hi ((hh j).2.2.2.1.symm.trans ((congrArg (first G (centers G D K c)) he).trans
      (hh k).2.2.2.1))
  · intro j k he
    exact hi ((hh j).2.2.2.2.symm.trans ((congrArg (first G (centers G D K a)) he).trans
      (hh k).2.2.2.2))
  · intro j k he
    dsimp only at he
    exact (hh j).2.2.1 (hd.unique (first_edge (hh j).1).1
      (he.symm ▸ (first_edge (hh k).2.1).1))

def usable (G : I → I → Prop) (side : I → Bool) (d : B → Block I)
    (x : Bits I) (a c : B) (t : Bool) :=
  (pruned G (pool G d x) (spare G d x) a c).filter fun i => (!side i) = t

omit [Fintype B] in
theorem arm_star (hs : Across G side) (hi : i ∈ usable G side d x a c t) :
    Star G d a c side t x (first G (pool G d x a) i) (first G (pool G d x c) i) i := by
  obtain ⟨ha,hc⟩ := mem_filter.mp hi
  obtain ⟨hl,hr,_⟩ := arm_facts ha
  obtain ⟨hu,he⟩ := first_edge hl
  obtain ⟨hv,hg⟩ := first_edge hr
  have hh (j : I) (hj : G j i) : side j = t := by
    have hn := hs _ _ hj
    rw [← hc]
    cases h₁ : side i <;> cases h₂ : side j <;> simp [h₁,h₂] at hn ⊢
  exact ⟨(in_pool.mp hu).1,(in_pool.mp hv).1,(in_spare.mp (targets_sub hl)).1,he,hg,
    (in_pool.mp hu).2.2,(in_pool.mp hv).2.2,hh _ he,hh _ hg⟩

omit [Fintype B] in
theorem realize (hs : Across G side) (d : B → Block I) (x : Bits I)
    (a c : B) (t : Bool) :
    Stars G d a c side t x (usable G side d x a c t).card := by
  let S := usable G side d x a c t
  let f : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  have hh (j : Fin S.card) := (f j).property
  have hi := Subtype.val_injective.comp f.injective
  exact ⟨_,_,_,arm_pairs (pool_apart G d x) hi (fun j => (mem_filter.mp (hh j)).1),
    hi,fun j => arm_star hs (hh j)⟩

omit [Fintype B] in
theorem both_colors (G : I → I → Prop) (side : I → Bool) (d : B → Block I)
    (x : Bits I) (a c : B) :
    (∑ t, (usable G side d x a c t).card) =
      (pruned G (pool G d x) (spare G d x) a c).card := by
  exact (card_eq_sum_card_fiberwise (f := fun i => !side i)
    (s := pruned G (pool G d x) (spare G d x) a c) (t := univ)
      (fun _ _ => mem_univ _)).symm

end

end Mettapedia.Combinatorics.WitnessRigidity.SkipSparse
