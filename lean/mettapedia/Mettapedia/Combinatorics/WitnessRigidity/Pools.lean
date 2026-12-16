import Mettapedia.Combinatorics.WitnessRigidity.Opposite
import Mettapedia.Combinatorics.WitnessRigidity.Search

/-!
# Sharp membership query complexity of a single marginal

At minimum, with the pivot and the empty witness known, there are
two equal pools of possibilities for the opposite witness. A bit
outside the pivot picks a pool. Searching these pools matches the
adversarial lower bounds exactly, including rounding.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Y B C S x y : Finset ι}
  {a i j : ι} {k : ℕ}
variable {u : ι} {U T : Finset ι}
variable {f : Finset ι → F} {z : Finset ι}

namespace Hidden

omit [Fintype ι] in
theorem recover_even (he : Even S.card) (u : ι) : balance u (S.erase u) = S := by
  by_cases hu : u ∈ S
  · have hn : ¬ Even (S.erase u).card := by
      rwa [← Nat.even_add_one,card_erase_add_one hu]
    rw [balance,ite_eq_right hn,insert_erase hu]
  · rw [erase_eq_of_notMem hu,balance,ite_eq_left he]

def choicesFor (Y : Finset ι) (j : ι) (b : Bool) :=
  Yᶜ.powerset.filter fun B => Even B.card ∧ decide (j ∈ B) = b

def pool (Y : Finset ι) (j : ι) (b : Bool) :=
  (choicesFor Y j b).image fun B => Y ∪ B

theorem pool_bound (hu : u ∉ Y) (hj : j ∈ Yᶜ.erase u) (b : Bool) :
    (pool Y j b).card ≤ 2^(Yᶜ.card - 2) := by
  have he : ((Yᶜ.erase u).erase j).powerset.card = 2^(Yᶜ.card - 2) := by
    rw [card_powerset, card_erase_of_mem hj,card_erase_of_mem (mem_compl.mpr hu),Nat.sub_sub]
  rw [← he]
  refine le_trans (card_image_le (s := choicesFor Y j b) (f := fun B => Y ∪ B)) ?_
  apply card_le_card_of_injOn (fun B => (B.erase u).erase j)
  · intro B hB
    exact mem_powerset.mpr (erase_subset_erase j (erase_subset_erase u
      (mem_powerset.mp (mem_filter.mp hB).1)))
  · intro B hB C hC h
    obtain ⟨_,hb,hb'⟩ := mem_filter.mp hB
    obtain ⟨_,hc,hc'⟩ := mem_filter.mp hC
    have hh : j ∈ B.erase u ↔ j ∈ C.erase u := by
      have he : j ∈ B ↔ j ∈ C := by simpa using hb'.trans hc'.symm
      simp only [mem_erase,he]
    have h₀ : B.erase u = C.erase u := by
      change (B.erase u).erase j = (C.erase u).erase j at h
      by_cases hj' : j ∈ B.erase u
      · rw [← insert_erase hj',← insert_erase (hh.mp hj'),h]
      · rwa [erase_eq_of_notMem hj',erase_eq_of_notMem (mt hh.mpr hj')] at h
    rw [← recover_even hb u,← recover_even hc u,h₀]

def answer (Y : Finset ι) (b : Bool) : ℕ := if b then 2^(Y.card - 1) else 0

theorem Minimum.pools (h : Minimum Y f) (hj : j ∉ Y) :
    ∃ b, onCount f j = answer Y b ∧ (∃ x ∈ pool Y j b, f x ≠ 0) ∧
      ∀ x ∈ pool Y j (!b), f x = 0 := by
  obtain ⟨B,hb,he,hx⟩ := h.opposite
  refine ⟨decide (j ∈ B),?_,⟨Y ∪ B,?_,hx⟩,?_⟩
  · rw [h.marginal subset_union_left hx]
    simp [answer,hj]
  · exact mem_image.mpr ⟨B,mem_filter.mpr ⟨mem_powerset.mpr hb,he,rfl⟩,rfl⟩
  · intro x hs
    obtain ⟨C,hc,rfl⟩ := mem_image.mp hs
    obtain ⟨_,_,hd⟩ := mem_filter.mp hc
    by_contra hn
    have eq := h.unique hx hn ((inter_eq_right.mpr subset_union_left).trans
      (inter_eq_right.mpr subset_union_left).symm)
    have hh : (j ∈ B) = (j ∈ C) := by
      simpa [hj] using congrArg (fun z => j ∈ z) eq
    simp [hh] at hd

theorem exact_queries_iff (ha : a ∈ Y) (hu : u ∉ Y) (hj : j ∈ Yᶜ.erase u) :
    (∃ t : QueryTree (Finset ι) F ℕ k, ∀ f, Minimum Y f → t.run f = onCount f j) ↔
      2^(Yᶜ.card - 2) ≤ k := by
  constructor
  · rintro ⟨t,h⟩
    exact marginal_queries ha hu hj t h
  · intro hk
    obtain ⟨t,ht⟩ := QueryTree.search (V := F) (pool Y j true) (answer Y true) (answer Y false)
      ((pool_bound hu hj _).trans hk)
    refine ⟨t, fun f h => ?_⟩
    obtain ⟨b,hb,hp,hn⟩ := h.pools (mem_compl.mp (mem_erase.mp hj).2)
    rw [ht,hb]
    cases b
    · exact ite_eq_right (by rintro ⟨x,hx,hne⟩; exact hne (hn _ hx))
    · exact ite_eq_left hp

theorem randomized_queries_iff (ha : a ∈ Y) (hu : u ∉ Y) (hj : j ∈ Yᶜ.erase u) :
    (∃ t : QueryTree.Coins → QueryTree (Finset ι) F ℕ k,
      ∀ f, Minimum Y f → 4 ≤ (univ.filter fun s => (t s).run f = onCount f j).card) ↔
      2^(Yᶜ.card - 2) ≤ 3 * k := by
  constructor
  · rintro ⟨t,h⟩
    apply randomized_marginal_queries ha hu hj t
    intro f hf
    rw [show Fintype.card QueryTree.Coins = 6 by decide]
    have := h f hf
    omega
  · intro hk
    obtain ⟨t,ht⟩ := QueryTree.pool_search (V := F) (pool Y j) (answer Y)
      (fun b => (pool_bound hu hj b).trans hk)
    refine ⟨t,fun f h => ?_⟩
    obtain ⟨b,hb,hp,hn⟩ := h.pools (mem_compl.mp (mem_erase.mp hj).2)
    rw [hb]
    exact ht f b hp hn

end Hidden

end Mettapedia.Combinatorics.WitnessRigidity
