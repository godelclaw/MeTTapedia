import Mettapedia.Combinatorics.WitnessRigidity.GenericCompletionMultiplicity

/-!
# Exact support of a generic completion
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.GenericCompletion
open Finset Matrix MvPolynomial PrimitiveRows WideMinors
open scoped Classical

variable {r a : ℕ} {σ K J I : Type*}

variable [Field K] {s : Finset (Fin r)} {j : Fin r → J}
 {D : Table r J K}

noncomputable def bases (s : Finset (Fin r)) (D : Table r J K) (j : Fin r → J) :=
  (univ.powersetCard s.card).filter (FreeOn s D j)

theorem formula (s : Finset (Fin r)) (D : Table r J K) (hj : Function.Injective j) :
    (minors (hybrid s D) j).support.card = (bases s D j).card * (r - s.card).factorial := by
  rw [minors,(reads s D hj).count]
  change (univ.filter fun u : Places s =>
    eval (select K j u) (minors (hybrid s D) j) ≠ 0).card = _
  simp only [assignment hj]
  exact collect s _

theorem label (x : Finset (Fin r)) (card : x.card = a) :
    ∃ c : Fin a → Fin r, Function.Injective c ∧ univ.image c = x := by
  let e := (Fintype.equivFinOfCardEq ((Fintype.card_coe x).trans card)).symm
  refine ⟨fun i => (e i).val,fun _ _ h => e.injective (Subtype.ext h),?_⟩
  ext k
  constructor
  · intro hk
    obtain ⟨i,_,rfl⟩ := mem_image.mp hk
    exact (e i).property
  intro hk
  obtain ⟨i,hi⟩ := e.surjective ⟨k,hk⟩
  exact mem_image.mpr ⟨i,mem_univ _,congrArg Subtype.val hi⟩

theorem positive (hj : Function.Injective j) :
    minors (hybrid s D) j ≠ 0 ↔ (bases s D j).Nonempty := by
  rw [← support_nonempty,← Finset.card_pos,formula _ _ hj,← Finset.card_pos]
  exact ⟨fun p => Nat.pos_of_mul_pos_right p,fun p => Nat.mul_pos p (Nat.factorial_pos _)⟩

theorem sharp (s : Finset (Fin r)) (D : Table r J K) (hj : Function.Injective j)
    (all : ∀ x : Finset (Fin r), x.card = s.card → FreeOn s D j x) :
    TightWeights.Sharp ((hybrid s D).submatrix id j) s := by
  have le : s.card ≤ r := by simpa using card_le_univ s
  have eq : bases s D j = univ.powersetCard s.card :=
    Finset.filter_true_of_mem fun x hx => all x (mem_powersetCard.mp hx).2
  change s.card.factorial * (minors (hybrid s D) j).support.card = _
  rw [formula s D hj,eq,card_powersetCard,card_univ,Fintype.card_fin,
    ← mul_assoc,mul_comm s.card.factorial,Nat.choose_mul_factorial_mul_factorial le]

end Mettapedia.Combinatorics.WitnessRigidity.GenericCompletion
