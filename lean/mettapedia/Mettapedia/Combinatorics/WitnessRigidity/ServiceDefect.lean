import Mettapedia.Combinatorics.WitnessRigidity.ServiceExtension

/-!
# Hall deficiency with discarded requests and arbitrary new pairs
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Service
open Finset FiniteCoupling
open scoped Classical BigOperators

noncomputable section


variable {X Z Y : Type*} [Fintype X] [Fintype Z] [Preorder Y]
variable {d : X → Y} {s : Z → Y} {p q : ℕ} {u v : Finset X}

variable {k b : ℕ}

def Shortfall (d : X → Y) (s : Z → Y) (k b : ℕ) :=
  ∀ u : Finset X, u.card ≤ (access d s u).card*k + b

def slots (d : X → Y) (s : Z → Y) (k : ℕ) (x : X) :=
  above s (d x) ×ˢ (univ : Finset (Fin k))

omit [Fintype X] in
theorem slot_count (d : X → Y) (s : Z → Y) (k : ℕ) (u : Finset X) :
    (u.biUnion (slots d s k)).card = (access d s u).card*k := by
  have he : u.biUnion (slots d s k) = access d s u ×ˢ (univ : Finset (Fin k)) := by
    ext ⟨z,i⟩
    simp [slots,mem_access,above]
  rw [he,card_product,card_univ,Fintype.card_fin]

omit [Fintype X] in
theorem discount (d : X → Y) (s : Z → Y) (k : ℕ) (e : Finset X)
    (h : ∀ u : Finset X, Disjoint u e → u.card ≤ (access d s u).card*k) :
    Shortfall d s k e.card := by
  intro u
  have he := h (u \ e) sdiff_disjoint
  have hl := he.trans (Nat.mul_le_mul_right k (card_le_card (grow sdiff_subset)))
  have ht := card_le_card (show u ⊆ (u \ e) ∪ e by grind)
  exact ht.trans (card_union_le _ _ |>.trans (Nat.add_le_add_right hl _))

/-- The extra right-hand slots are universal, so any nonempty neighborhood
acquires exactly the stated allowance. -/
theorem remove_iff :
    Shortfall d s k b ↔
      ∃ e : Finset X, e.card ≤ b ∧
        ∀ u : Finset X, Disjoint u e → u.card ≤ (access d s u).card*k := by
  constructor
  · intro h
    let T (x : X) := (slots d s k x).disjSum (univ : Finset (Fin b))
    have hh (u : Finset X) : u.card ≤ (u.biUnion T).card := by
      rcases u.eq_empty_or_nonempty with h₀|⟨x,hx⟩
      · simp [h₀]
      have he : u.biUnion T = (u.biUnion (slots d s k)).disjSum (univ : Finset (Fin b)) := by
        ext t
        cases t <;> simp [T]
        exact ⟨x,hx⟩
      rw [he,card_disjSum,slot_count,card_univ,Fintype.card_fin]
      exact h u
    obtain ⟨f,hf,ht⟩ := (all_card_le_biUnion_card_iff_existsInjective' T).mp hh
    let e := univ.filter (fun x => ∃ j, f x = Sum.inr j)
    have hs : e.image f ⊆ (∅ : Finset (Z × Fin k)).disjSum (univ : Finset (Fin b)) := by
      intro t hmem
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hmem
      obtain ⟨j,hj⟩ := (mem_filter.mp hx).2
      simp [hj]
    have hb := card_le_card hs
    rw [card_image_of_injective e hf,card_disjSum,card_univ,Fintype.card_fin,card_empty,zero_add] at hb
    refine ⟨e,hb,?_⟩
    intro u hu
    have hu' : u.image f ⊆ (u.biUnion (slots d s k)).disjSum (∅ : Finset (Fin b)) := by
      intro t h₁
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h₁
      have ha := ht x
      cases he : f x with
      | inl t =>
        rw [he] at ha
        exact inl_mem_disjSum.mpr (mem_biUnion.mpr ⟨x,hx,inl_mem_disjSum.mp ha⟩)
      | inr j =>
        exact (disjoint_left.mp hu hx (show x ∈ e by simp [e,he])).elim
    have hl := card_le_card hu'
    rwa [card_image_of_injective u hf,card_disjSum,slot_count,card_empty,add_zero] at hl
  rintro ⟨e,he,h⟩ u
  exact (discount d s k e h u).trans (Nat.add_le_add_left he _)

end

end Mettapedia.Combinatorics.WitnessRigidity.Service
