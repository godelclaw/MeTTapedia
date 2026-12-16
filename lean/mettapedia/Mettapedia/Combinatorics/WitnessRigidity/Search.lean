import Mettapedia.Combinatorics.WitnessRigidity.Queries

/-!
# Exact and bounded-error search in two pools

One of two pools contains a positive query. Testing one whole pool
suffices for certainty. For error one third, cover each pool by
three blocks. Uniformly choose one of the six blocks, query it, and
on failure guess the opposite pool.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {Q V A : Type*} [Zero V] [DecidableEq V] {k : ℕ}

namespace QueryTree

theorem search (U : Finset Q) (yes no : A) (hk : U.card ≤ k) :
    ∃ t : QueryTree Q V A k, ∀ f, t.run f = if ∃ q ∈ U, f q ≠ 0 then yes else no := by
  classical
  induction U using Finset.induction_on generalizing k with
  | empty => exact ⟨.done no, fun f => by simp [run]⟩
  | insert q U h ih =>
    rw [card_insert_of_notMem h] at hk
    cases k with
    | zero => omega
    | succ k =>
      obtain ⟨t,ht⟩ := ih (k := k) (by omega)
      refine ⟨.ask q (fun v => if v = 0 then t else .done yes), fun f => ?_⟩
      by_cases he : f q = 0 <;> simp [run,he,ht]

theorem three_blocks (U : Finset Q) (hk : U.card ≤ 3*k) :
    ∃ B : Fin 3 → Finset Q, (∀ a, (B a).card ≤ k ∧ B a ⊆ U) ∧
      ∀ q ∈ U, ∃ a, q ∈ B a := by
  classical
  have hc : Fintype.card U ≤ Fintype.card (Fin 3 × Fin k) := by
    simpa [Fintype.card_prod] using hk
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  let L (a : Fin 3) := U.attach.filter fun q => (e q).1 = a
  refine ⟨fun a => (L a).image Subtype.val, fun a => ⟨?_,?_⟩,?_⟩
  · have h : (L a).card ≤ (univ : Finset (Fin k)).card := by
      apply card_le_card_of_injOn (fun q => (e q).2)
      · exact fun _ _ => mem_univ _
      · intro x hx y hy hxy
        exact e.injective (Prod.ext (((mem_filter.mp hx).2).trans (mem_filter.mp hy).2.symm) hxy)
    simpa using card_image_le (f := Subtype.val) |>.trans h
  · intro q hq
    obtain ⟨t,_,rfl⟩ := mem_image.mp hq
    exact t.property
  · intro q hq
    exact ⟨_,mem_image.mpr ⟨⟨q,hq⟩,mem_filter.mpr ⟨mem_attach ..,rfl⟩,rfl⟩⟩

abbrev Coins := Bool × Fin 3

theorem pool_search (U : Bool → Finset Q) (value : Bool → A) [DecidableEq A]
    (hk : ∀ b, (U b).card ≤ 3*k) :
    ∃ t : Coins → QueryTree Q V A k,
      ∀ f b, (∃ q ∈ U b, f q ≠ 0) → (∀ q ∈ U (!b), f q = 0) →
        4 ≤ (univ.filter fun s => (t s).run f = value b).card := by
  classical
  choose B hb hc using fun b => three_blocks (U b) (hk b)
  choose t ht using fun b a => search (V := V) (B b a) (value b) (value (!b)) (hb b a).1
  refine ⟨fun s => t s.1 s.2,?_⟩
  rintro f b ⟨q,hq,hn⟩ he
  obtain ⟨a,ha⟩ := hc b q hq
  let good := insert (b,a) ((univ : Finset (Fin 3)).image fun r => (!b,r))
  have hg : good.card = 4 := by
    exact (show ∀ x : Bool, ∀ i : Fin 3,
      (insert (x,i) ((univ : Finset (Fin 3)).image fun r => (!x,r))).card = 4 by decide) b a
  rw [← hg]
  apply card_le_card
  intro s hs
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rcases mem_insert.mp hs with rfl|hs
  · exact (ht b a f).trans (ite_eq_left ⟨q,ha,hn⟩)
  · obtain ⟨r,_,rfl⟩ := mem_image.mp hs
    have h₀ : ¬∃ z ∈ B (!b) r, f z ≠ 0 := by
      rintro ⟨z,hz,hne⟩
      exact hne (he z ((hb (!b) r).2 hz))
    simpa only [ite_eq_right h₀,Bool.not_not] using ht (!b) r f

end QueryTree

end Mettapedia.Combinatorics.WitnessRigidity
