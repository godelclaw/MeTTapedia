import Mettapedia.Combinatorics.WitnessRigidity.FiniteCouplingProduct

/-!
# Tight Hall sets and exact transfer under changes of representation
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FiniteCoupling
open Finset
open scoped Classical BigOperators

noncomputable section


variable {X Z Y Y' : Type*} [Fintype X] [Fintype Z] [Preorder Y] [Preorder Y']
variable {d : X → Y} {s : Z → Y} {p q : ℕ}

theorem factor_hall :
    Factor d s p q ↔ ∀ u : Finset X, u.card*q ≤ (access d s u).card*p := by
  constructor
  · intro h u
    let Q (a : Y) := ∃ x ∈ u, d x ≤ a
    have hm : Monotone Q := by
      rintro a b hab ⟨x,hx,he⟩
      exact ⟨x,hx,he.trans hab⟩
    have ht : u.card ≤ mass d Q := by
      apply card_le_card
      intro x hx
      simp only [mem_filter,mem_univ,true_and]
      exact ⟨x,hx,le_rfl⟩
    have he : mass s Q = (access d s u).card := by
      unfold mass
      congr 1
      ext z
      simp [Q,mem_access]
    rw [← he]
    exact (Nat.mul_le_mul_right q ht).trans (h Q hm)
  intro h Q hm
  let u := univ.filter (fun x => Q (d x))
  have ht : access d s u ⊆ univ.filter (fun z => Q (s z)) := by
    intro z hz
    obtain ⟨x,hx,he⟩ := mem_access.mp hz
    exact mem_filter.mpr ⟨mem_univ _,hm he (mem_filter.mp hx).2⟩
  exact (h u).trans (Nat.mul_le_mul_right p (card_le_card ht))

theorem tight_hall (hp : 0 < p) (hq : 0 < q) (h : Factor d s p q) :
    ExactFactor d s p q ↔ ∃ u : Finset X, 0 < u.card ∧ u.card*q = (access d s u).card*p := by
  constructor
  · rintro ⟨_,_,Q,hm,hs,he⟩
    let u := univ.filter (fun x => Q (d x))
    have ht : access d s u ⊆ univ.filter (fun z => Q (s z)) := by
      intro z hz
      obtain ⟨x,hx,hle⟩ := mem_access.mp hz
      exact mem_filter.mpr ⟨mem_univ _,hm hle (mem_filter.mp hx).2⟩
    exact ⟨u,Nat.pos_of_mul_pos_right (he.symm ▸ Nat.mul_pos hs hp : 0 < mass d Q*q),
      le_antisymm (factor_hall.mp h u) ((Nat.mul_le_mul_right p (card_le_card ht)).trans_eq he.symm)⟩
  rintro ⟨u,hu,he⟩
  let Q (a : Y) := ∃ x ∈ u, d x ≤ a
  have hm : Monotone Q := by
    rintro a b hab ⟨x,hx,hx'⟩
    exact ⟨x,hx,hx'.trans hab⟩
  have ht : u.card ≤ mass d Q := by
    apply card_le_card
    intro x hx
    simp only [mem_filter,mem_univ,true_and]
    exact ⟨x,hx,le_rfl⟩
  have hs : mass s Q = (access d s u).card := by
    unfold mass
    congr 1
    ext z
    simp [Q,mem_access]
  rw [← hs] at he
  refine ⟨hq,h,Q,hm,?_,le_antisymm (h _ hm) (he.symm.trans_le (Nat.mul_le_mul_right q ht))⟩
  exact Nat.pos_of_mul_pos_right (he ▸ Nat.mul_pos hu hq : 0 < mass s Q*p)

end

end Mettapedia.Combinatorics.WitnessRigidity.FiniteCoupling
