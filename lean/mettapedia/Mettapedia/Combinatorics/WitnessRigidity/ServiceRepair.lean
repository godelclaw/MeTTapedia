import Mettapedia.Combinatorics.WitnessRigidity.ServiceDefect

/-!
# The exact number of new matches for an integral service bound
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Service
open Finset FiniteCoupling
open scoped Classical BigOperators

noncomputable section


variable {X Z Y : Type*} [Fintype X] [Fintype Z] [Preorder Y]
variable {d : X → Y} {s : Z → Y} {p q : ℕ} {u v : Finset X}

variable {k b : ℕ}

theorem repair_lower {E : Finset (X × Z)} (h : Routes ask (addPairs d s E) (fun _ => k)) :
    Fintype.card X ≤ Fintype.card Z*k ∧ Shortfall d s k E.card := by
  have ht := factor_hall.mp (factor_one.mp h)
  constructor
  · have hc := ht univ
    rw [card_univ,mul_one] at hc
    exact hc.trans (Nat.mul_le_mul_right k (card_le_univ _))
  apply remove_iff.mpr
  refine ⟨E.image Prod.fst,card_image_le,?_⟩
  intro u hu
  have he : access ask (addPairs d s E) u ⊆ access d s u := by
    intro z hz
    obtain ⟨x,hx,hxz⟩ := mem_access.mp hz
    rcases new_edge.mp hxz with he|he
    · exact mem_access.mpr ⟨x,hx,he⟩
    exact (disjoint_left.mp hu hx (mem_image.mpr ⟨(x,z),he,rfl⟩)).elim
  have hc := ht u
  rw [mul_one] at hc
  exact hc.trans (Nat.mul_le_mul_right k (card_le_card he))

theorem repair_upper (hc : Fintype.card X ≤ Fintype.card Z*k) (h : Shortfall d s k b) :
    ∃ E : Finset (X × Z), E.card ≤ b ∧ Routes ask (addPairs d s E) (fun _ => k) := by
  obtain ⟨e,he,hu⟩ := remove_iff.mp h
  let T (x : X) := if x ∈ e then univ else slots d s k x
  have hh (u : Finset X) : u.card ≤ (u.biUnion T).card := by
    by_cases hn : Disjoint u e
    · have heq : u.biUnion T = u.biUnion (slots d s k) := by
        ext t
        simp only [mem_biUnion]
        exact exists_congr fun x => and_congr_right fun hx => by
          simp [T,disjoint_left.mp hn hx]
      rw [heq,slot_count]
      exact hu u hn
    obtain ⟨x,hx,hxe⟩ := not_disjoint_iff.mp hn
    have heq : u.biUnion T = univ :=
      eq_univ_of_forall (fun t => mem_biUnion.mpr ⟨x,hx,by simp [T,hxe]⟩)
    rw [heq,card_univ,Fintype.card_prod,Fintype.card_fin]
    exact (card_le_univ _).trans hc
  obtain ⟨f,hf,ht⟩ := (all_card_le_biUnion_card_iff_existsInjective' T).mp hh
  let E := e.image fun x => (x,(f x).1)
  refine ⟨E,card_image_le.trans he,fun x => ⟨(f x).1,(f x).2⟩,?_,?_⟩
  · intro x y heq
    exact hf (congrArg (fun w : Σ _ : Z, Fin k => (w.1,w.2)) heq)
  intro x
  apply new_edge.mpr
  by_cases hx : x ∈ e
  · exact Or.inr (mem_image_of_mem _ hx)
  have he := ht x
  rw [show T x = slots d s k x by simp [T,hx]] at he
  exact Or.inl (mem_filter.mp (mem_product.mp he).1).2

theorem repair_iff :
    (∃ E : Finset (X × Z), E.card ≤ b ∧ Routes ask (addPairs d s E) (fun _ => k)) ↔
      Fintype.card X ≤ Fintype.card Z*k ∧ Shortfall d s k b := by
  refine ⟨?_,fun h => repair_upper h.1 h.2⟩
  rintro ⟨E,he,h⟩
  obtain ⟨hc,ht⟩ := repair_lower h
  exact ⟨hc,fun u => (ht u).trans (Nat.add_le_add_left he _)⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.Service
