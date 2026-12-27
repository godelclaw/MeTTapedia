import Mettapedia.Combinatorics.WitnessRigidity.GaussianDualEight

/-!
# Cover by planes and individual projective points including repeated coefficients
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.GaussianCover
open AddMonoidAlgebra GaussianTerm GaussianStar Finset
open scoped Classical

variable {F : Frame} {y z : Row} {i j k : Idx} {S : Finset Row}

theorem matched_pair (h : Tri i j k) (s : Hits y k) (a : F.Solves y) (e : F.A k = F.C) :
    F.A i = F.A j := by
  have b := s.sum h a
  rw [e,sub_self] at b
  have r : F.A i = F.A j*((-(y j))*(y i)⁻¹).pol := by
    apply mul_right_cancel₀ (y i).pol_ne
    rw [Term.pol_mul,mul_assoc,mul_assoc (Term.pol _),← Term.pol_mul (y i)⁻¹,
      inv_mul_cancel,Term.pol_one,mul_one,Term.pol_neg,mul_neg]
    exact eq_neg_of_add_eq_zero_left b
  exact ((F.side i).ratio (F.side j) r).2

def Covers (S : Finset Row) (T : Finset Idx) (U : Finset Row) :=
  ∀ y ∈ S, (∃ i ∈ T, Hits y i) ∨ y ∈ U

theorem cover (a : ∀ y ∈ S, F.Solves y) :
    ∃ T U, Covers S T U ∧ 2*T.card + U.card ≤ 8 := by
  by_cases d : ∀ k, F.A k ≠ F.C
  · exact ⟨∅,S,fun _ e => .inr e,by simpa using GaussianDual.eight a d⟩
  push Not at d
  obtain ⟨k,e⟩ := d
  obtain ⟨i,j,h⟩ := sides k
  let B := missed S i ∪ missed S j
  have l : B.card ≤ 2 := le_trans (card_union_le _ _) (Nat.add_le_add (missed_le a i) (missed_le a j))
  have g : Covers S {i,j,k} (B ∪ missed S k) := by
    intro y p
    have t := blocks_cover a h p
    simp only [block,mem_union,mem_points,mem_missed] at t
    simp only [B,mem_union,mem_missed,mem_insert,mem_singleton,exists_eq_or_imp,
      exists_eq_left]
    tauto
  by_cases q : F.A i = F.A j
  · refine ⟨univ,B,?_,by simp [Idx]; omega⟩
    intro y p
    rcases g y p with ⟨r,_,t⟩ | b
    · exact .inl ⟨r,mem_univ _,t⟩
    right
    rcases mem_union.mp b with b | b
    · exact b
    exact ((mem_missed.mp b).2.ne h (a y p) q).elim
  refine ⟨{i,j},B ∪ missed S k,?_,?_⟩
  · intro y p
    rcases g y p with ⟨r,u,t⟩ | b
    · rcases h.all r with rfl | rfl | rfl
      · exact .inl ⟨_,mem_insert_self ..,t⟩
      · exact .inl ⟨_,by simp,t⟩
      exact (q (matched_pair h t (a _ p) e)).elim
    exact .inr b
  have u := card_union_le B (missed S k)
  have v := missed_le a k
  have w := card_le_two (a := i) (b := j)
  omega

end Mettapedia.Combinatorics.WitnessRigidity.GaussianCover
