/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Colouring finite interaction supports

If each support has at most `B` coordinates and each coordinate occurs in
at most `D` supports, any palette larger than `D*B` separates all distinct
coordinates of each support. The palette is independent of the number of
coordinates and factors.
-/
noncomputable section
open Finset
open scoped Classical
namespace Mettapedia.Combinatorics.FiniteSupportColoring

variable {ι P : Type*} [Fintype ι] [DecidableEq ι]

lemma exists_colouring_of_neighbours (R : ι → ι → Prop)
    (hsym : ∀ i j, R i j → R j i) (hirr : ∀ i, ¬R i i)
    {N : ℕ} (hN : 0 < N) (hdeg : ∀ i, (univ.filter (R i)).card < N) :
    ∃ c : ι → Fin N, ∀ i j, R i j → c i ≠ c j := by
  classical
  have h (s : Finset ι) : ∃ c : ι → Fin N,
      ∀ i ∈ s, ∀ j ∈ s, R i j → c i ≠ c j := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => ⟨0,hN⟩, by simp⟩
    | @insert a s ha ih =>
      obtain ⟨c,hc⟩ := ih
      have hh : ((s.filter (R a)).image c).card < (univ : Finset (Fin N)).card := by
        rw [card_univ,Fintype.card_fin]
        exact (card_image_le.trans (card_le_card (filter_subset_filter _ (subset_univ s)))).trans_lt (hdeg a)
      obtain ⟨v,_,hv⟩ := exists_mem_notMem_of_card_lt_card hh
      refine ⟨Function.update c a v, ?_⟩
      intro i hi j hj hij
      by_cases hi' : i = a
      · subst i
        have hj' : j ≠ a := by intro h; subst j; exact hirr a hij
        simp only [Function.update_self,Function.update_of_ne hj']
        intro h
        apply hv
        exact mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_of_mem_insert_of_ne hj hj',hij⟩,h.symm⟩
      · by_cases hj' : j = a
        · subst j
          simp only [Function.update_of_ne hi',Function.update_self]
          intro h
          apply hv
          exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_of_mem_insert_of_ne hi hi',hsym i a hij⟩,h⟩
        · simp only [Function.update_of_ne hi',Function.update_of_ne hj']
          exact hc i (mem_of_mem_insert_of_ne hi hi') j (mem_of_mem_insert_of_ne hj hj') hij
  obtain ⟨c,hc⟩ := h univ
  exact ⟨c, fun i j => hc i (mem_univ i) j (mem_univ j)⟩

theorem exists_colouring [Fintype P] (S : P → Finset ι) {B D N : ℕ}
    (hB : ∀ p, (S p).card ≤ B)
    (hD : ∀ i, (univ.filter (fun p => i ∈ S p)).card ≤ D)
    (hN : D*B < N) :
    ∃ c : ι → Fin N, ∀ p, ∀ i ∈ S p, ∀ j ∈ S p, c i = c j → i = j := by
  classical
  let R := fun i j => i ≠ j ∧ ∃ p, i ∈ S p ∧ j ∈ S p
  have hdeg (i : ι) : (univ.filter (R i)).card < N := by
    have hs : univ.filter (R i) ⊆ (univ.filter (fun p => i ∈ S p)).biUnion S := by
      intro j hj
      obtain ⟨_,p,hip,hjp⟩ := (mem_filter.mp hj).2
      exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨mem_univ p,hip⟩,hjp⟩
    have hh : ((univ.filter (fun p => i ∈ S p)).biUnion S).card ≤
        (univ.filter (fun p => i ∈ S p)).card * B := by
      apply card_biUnion_le.trans
      simpa using sum_le_sum (s := univ.filter (fun p => i ∈ S p)) (fun p _ => hB p)
    exact (card_le_card hs).trans_lt
      ((hh.trans (Nat.mul_le_mul_right B (hD i))).trans_lt hN)
  obtain ⟨c,hc⟩ := exists_colouring_of_neighbours R
    (by rintro i j ⟨h,p,hi,hj⟩; exact ⟨h.symm,p,hj,hi⟩)
    (fun i h => h.1 rfl) (Nat.zero_le _ |>.trans_lt hN)
    (by intro i; convert! hdeg i using 1; congr)
  refine ⟨c, fun p i hi j hj he => ?_⟩
  by_contra hn
  exact hc i j ⟨hn,p,hi,hj⟩ he

end Mettapedia.Combinatorics.FiniteSupportColoring
