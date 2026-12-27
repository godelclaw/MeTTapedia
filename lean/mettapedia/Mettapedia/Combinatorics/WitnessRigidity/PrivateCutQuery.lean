import Mettapedia.Combinatorics.WitnessRigidity.PrivateCutMatching

/-!
# An additive penalty for arbitrary binary comparison proofs of the permutation query
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PrivateCut
open Finset Mettapedia.Combinatorics.WitnessRigidity.Comparison Mettapedia.Combinatorics.WitnessRigidity.ProofPullback
open scoped Classical

variable {X Y : Type*} {m n : ℕ} {F : Source X Y m} {D : ℕ → Test X Y}

noncomputable section

variable {A : Type*} [Fintype A] (B : Fin m ≃ A × A)

theorem query_escape (k : 3 ≤ Fintype.card A) :
    escape (fun i => matched (B i)) (fun i => incident (B i)) (query B) (Fintype.card A) := by
  intro s size i j n hi hj
  by_contra! h
  have force (a b) (l : a ≠ (B i).1) (r : b ≠ (B i).2)
      (contact : a = (B j).1 ∨ b = (B j).2) : index B a b ∈ s := by
    obtain ⟨p,v,t⟩ := assign l r
    obtain ⟨z,iz,ze⟩ : ∃ z, incident (B j) z ∧ incident (a,b) z := by
      rcases contact with left|right
      · exact ⟨.inl a,left,rfl⟩
      exact ⟨.inr b,right,rfl⟩
    obtain ⟨u,hu,g⟩ := h p z v iz
    have e : exclusive (query B) (B.symm (a,b)) p z := by
      apply cell (query_tiles B)
      · rw [B.apply_symm_apply]; exact t
      · rw [B.apply_symm_apply]; exact ze
    rw [e.2 u g] at hu
    exact hu
  have ji : j.val ≠ i.val := fun e => n (Fin.ext e.symm)
  by_cases a : (B j).1 = (B i).1
  · have b : (B j).2 ≠ (B i).2 := fun z => n (B.injective (Prod.ext a z)).symm
    apply crowded size (index_right (B := B) (B j).2) hi hj ji (B i).1
    intro u hu
    exact ⟨force _ _ hu b (Or.inr rfl),fun e => hu (congrArg Prod.fst (index_at.mp e)),
      fun e => hu ((congrArg Prod.fst (index_at.mp e)).trans a)⟩
  have many (v) (hv : v ≠ (B i).2) : index B (B j).1 v ∈ s :=
    force _ _ a hv (Or.inl rfl)
  have miss (v) : index B (B j).1 v ≠ i.val :=
    by
      intro e
      have eq := congrArg Prod.fst (index_at.mp e)
      exact a eq
  by_cases b : (B j).2 = (B i).2
  · apply crowded size (index_left (B := B) (B j).1) hi hj ji (B i).2
    exact fun v hv => ⟨many v hv,miss v,
      fun e => hv ((congrArg Prod.snd (index_at.mp e)).trans b)⟩
  obtain ⟨c,_,out⟩ := exists_mem_notMem_of_card_lt_card
    (s := {(B i).1,(B j).1}) (t := univ)
    (by rw [card_univ]; exact lt_of_le_of_lt card_le_two k)
  simp only [mem_insert,mem_singleton,not_or] at out
  have extra := force c _ out.1 b (Or.inr rfl)
  have ne : index B c (B j).2 ≠ i.val := fun e => out.1 (congrArg Prod.fst (index_at.mp e))
  apply crowded size (index_left (B := B) (B j).1) hi extra ne (B i).2
  exact fun v hv => ⟨many v hv,miss v,fun e => out.2 (index_iff.mp e).1.symm⟩

theorem query_resists (k : 3 ≤ Fintype.card A) :
    resist (query B) (Fintype.card A) ∧ essential (query B) := by
  have eq := Fintype.card_congr B
  rw [Fintype.card_fin,Fintype.card_prod] at eq
  have wide : 2 ≤ m := by
    rw [eq]
    exact le_trans (by decide : 2 ≤ 3 * 3) (Nat.mul_le_mul k k)
  have e := ((query_tiles B).crossing (matched_distinct B k)
    (incident_distinct B)).essential wide
  exact ⟨(query_escape B k).resists (query_tiles B) e,e⟩

theorem matching_bound (k : 3 ≤ Fintype.card A) :
    lower (query B) (2 * m - 1 + Fintype.card A / 2) := by
  intro n D h
  obtain ⟨a,e⟩ := query_resists B k
  have eq := Fintype.card_congr B
  rw [Fintype.card_fin,Fintype.card_prod] at eq
  have many : Fintype.card A ≤ m := by
    rw [eq]
    simpa using Nat.mul_le_mul_left (Fintype.card A) (show 1 ≤ Fintype.card A by omega)
  have := a.bound e (by omega) many h
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.PrivateCut
