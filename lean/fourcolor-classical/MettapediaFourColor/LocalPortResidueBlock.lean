import MettapediaFourColor.LocalPortResidueTighten

/-!
# A smallest blocking set of demands

Each surviving demand has a private witness. It vanishes there
and nowhere else on the set. Any direction that moves that demand
must hit two others with opposite required adjustments.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Residues
open Mettapedia.GraphTheory.FourColor GoertzelV24FaceOrbitIncidence
open SphericalTurns
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {I : Type*} {W U : Submodule K (I → K)} {F T : Finset I}
  {i j k : I} {a b : K}

structure Block (W : Submodule K (I → K)) (T : Finset I) : Prop where
  fails : ¬ Works W T
  less : ∀ S, S ⊂ T → Works W S

theorem extract (h : ¬ Works W F) : ∃ T ⊆ F, Block W T := by
  let choices := F.powerset.filter fun T => ¬ Works W T
  obtain ⟨T,ht,least⟩ := choices.exists_min_image Finset.card
    ⟨F,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _),h⟩⟩
  obtain ⟨sub,fail⟩ := Finset.mem_filter.mp ht
  have inside := Finset.mem_powerset.mp sub
  refine ⟨T,inside,fail,fun S u => ?_⟩
  by_contra v
  have b : S ∈ choices := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (u.1.trans inside),v⟩
  exact (Finset.card_lt_card u).not_ge (least S b)

theorem Block.here (t : Block W T) : T.Nonempty := by
  by_contra empty
  exact t.fails ⟨0,W.zero_mem,fun i h => (empty ⟨i,h⟩).elim⟩

theorem Block.alone (t : Block W T) (hi : i ∈ T) :
    ∃ x ∈ W, x i = 0 ∧ ∀ j ∈ T, j ≠ i → x j ≠ 0 := by
  classical
  obtain ⟨x,p,h⟩ := t.less _ (Finset.erase_ssubset hi)
  have rest j hj (ne : j ≠ i) := h j (Finset.mem_erase.mpr ⟨ne,hj⟩)
  refine ⟨x,p,?_,rest⟩
  by_contra bad
  apply t.fails
  refine ⟨x,p,fun j hj => ?_⟩
  by_cases e : j = i
  · exact e.symm ▸ bad
  exact rest j hj e

def Separate (W : Submodule K (I → K)) (T : Finset I) : Prop :=
  ∀ i ∈ T, ∀ j ∈ T, i ≠ j → ∃ x ∈ W, x i = 0 ∧ x j ≠ 0

theorem Block.separate (t : Block W T) : Separate W T := by
  intro i hi j hj ne
  obtain ⟨x,p,e,h⟩ := t.alone hi
  exact ⟨x,p,e,h j hj ne.symm⟩

theorem Block.stops (t : Block W T) {i : I} {x y : I → K}
    (p : x ∈ W) (u : ∀ j ∈ T, j ≠ i → x j ≠ 0) (q : y ∈ W)
    (e : x i + y i ≠ 0) :
    ∃ j ∈ T, j ≠ i ∧ y j ≠ 0 ∧ x j + y j = 0 := by
  by_contra! h
  apply t.fails
  refine ⟨_,W.add_mem p q,fun j hj => ?_⟩
  change x j + y j ≠ 0
  by_cases ne : j = i
  · exact ne.symm ▸ e
  by_cases v : y j = 0
  · rw [v,add_zero]
    exact u j hj ne
  exact h j hj ne v

theorem Block.both (t : Block W T) (hi : i ∈ T) {y : I → K}
    (q : y ∈ W) (hit : y i ≠ 0) :
    ∃ x ∈ W, x i = 0 ∧ (∀ j ∈ T, j ≠ i → x j ≠ 0) ∧
      ∃ j ∈ T, ∃ k ∈ T, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧
        y j ≠ 0 ∧ y k ≠ 0 ∧ x j = -y j ∧ x k = y k := by
  obtain ⟨x,p,e,u⟩ := t.alone hi
  obtain ⟨j,hj,b,h,g⟩ := t.stops (i := i) p u q (by rwa [e,zero_add])
  obtain ⟨k,hk,c,r,l⟩ := t.stops (i := i) p u (W.neg_mem q) (by simpa [e] using hit)
  simp only [Pi.neg_apply,neg_ne_zero] at r
  have ej := eq_neg_of_add_eq_zero_left g
  have ek := sub_eq_zero.mp (show x k - y k = 0 by simpa [sub_eq_add_neg] using l)
  refine ⟨x,p,e,u,j,hj,k,hk,b,c,?_,h,r,ej,ek⟩
  rintro rfl
  exact (show ∀ a : K, a ≠ 0 → -a ≠ a by decide +kernel) _ h (ej.symm.trans ek)

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Residues
