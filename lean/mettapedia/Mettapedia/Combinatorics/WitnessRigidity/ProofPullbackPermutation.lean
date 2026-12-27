import Mettapedia.Combinatorics.WitnessRigidity.ProofPullbackCrossing

/-!
# Querying either endpoint of a matching
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ProofPullback
open Finset Mettapedia.Combinatorics.WitnessRigidity.Comparison
open scoped Classical

variable {X Y I : Type*}

noncomputable section

/- A row is a permutation, a column asks for its edge at a left or
right vertex, and the unique violated constraint names that edge. -/
variable {A : Type*} {m : ℕ}

def incident (e : A × A) : A ⊕ A → Prop
  | .inl a => a = e.1
  | .inr b => b = e.2

def matched (e : A × A) (p : Equiv.Perm A) := p e.1 = e.2

def query (B : Fin m ≃ A × A) : Source (Equiv.Perm A) (A ⊕ A) m :=
  fun i p v => ¬(matched (B i) p ∧ incident (B i) v)

variable (B : Fin m ≃ A × A)

theorem query_test (i : Fin m) : single (query B i) :=
  complement_rectangle _ _

theorem query_tiles : tiled (query B) (fun i => matched (B i)) (fun i => incident (B i)) := by
  refine ⟨by simp [query],?_⟩
  intro p v
  cases v with
  | inl a =>
    refine ⟨B.symm (a,p a),by simp [query,matched,incident],?_⟩
    intro i hi
    simp only [query,not_not,matched,incident] at hi
    apply B.injective
    rw [B.apply_symm_apply]
    exact Prod.ext hi.2.symm (by rw [hi.2,hi.1])
  | inr b =>
    refine ⟨B.symm (p.symm b,b),by simp [query,matched,incident],?_⟩
    intro i hi
    simp only [query,not_not,matched,incident] at hi
    apply B.injective
    rw [B.apply_symm_apply]
    exact Prod.ext (p.injective (by rw [p.apply_symm_apply,hi.1,hi.2])) hi.2.symm

theorem incident_distinct : incomparable (fun i => incident (B i)) := by
  intro i j ne
  by_cases e : (B i).1 = (B j).1
  · exact ⟨.inr (B i).2,rfl,fun g => ne (B.injective (Prod.ext e g))⟩
  exact ⟨.inl (B i).1,rfl,e⟩

theorem matched_distinct [Fintype A] (k : 3 ≤ Fintype.card A) :
    incomparable (fun i => matched (B i)) := by
  intro i j ne
  let p := Equiv.swap (B i).1 (B i).2
  have t : matched (B i) p := Equiv.swap_apply_left _ _
  by_cases e : matched (B j) p
  · have diff : (B i).2 ≠ (B j).2 := by
      intro q
      exact ne (B.injective (Prod.ext (p.injective (t.trans (q.trans e.symm))) q))
    obtain ⟨b,_,g⟩ := exists_mem_notMem_of_card_lt_card
      (s := {(B i).2,(B j).2}) (t := univ)
      (by rw [card_univ]; exact lt_of_le_of_lt card_le_two k)
    simp only [mem_insert,mem_singleton,not_or] at g
    refine ⟨p.trans (Equiv.swap (B j).2 b),?_,?_⟩
    · change Equiv.swap _ _ (p (B i).1) = _
      rw [t,Equiv.swap_apply_of_ne_of_ne diff (Ne.symm g.1)]
    change Equiv.swap _ _ (p (B j).1) ≠ _
    rw [e,Equiv.swap_apply_left]
    exact g.2
  exact ⟨p,t,e⟩

theorem query_bound [Fintype A] (k : 3 ≤ Fintype.card A) :
    lower (query B) (2 * Fintype.card A * Fintype.card A) := by
  have eq := Fintype.card_congr B
  rw [Fintype.card_fin,Fintype.card_prod] at eq
  rw [Nat.mul_assoc,← eq]
  have wide : 2 ≤ m := by
    rw [eq]
    exact le_trans (by decide : 2 ≤ 3 * 3) (Nat.mul_le_mul k k)
  exact ((query_tiles B).crossing (matched_distinct B k) (incident_distinct B)).lower wide

end

end Mettapedia.Combinatorics.WitnessRigidity.ProofPullback
