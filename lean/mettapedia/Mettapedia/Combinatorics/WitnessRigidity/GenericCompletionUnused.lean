import Mettapedia.Combinatorics.WitnessRigidity.GenericCompletionCells

/-!
# Unused columns and the kernel of the selected matrix
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.GenericCompletion
open Finset Matrix MvPolynomial PrimitiveRows WideMinors
open scoped Classical

variable {r a : ℕ} {σ K J I : Type*}

variable [Field K] {s : Finset (Fin r)} {j : Fin r → J}
 {D : Table r J K}

def vacant (u : Places s) : Finset (Fin r) := (univ.map u)ᶜ

theorem mem_vacant (u : Places s) (k : Fin r) :
    k ∈ vacant u ↔ ∀ i, u i ≠ k := by
  simp [vacant]

theorem vacant_card (u : Places s) : (vacant u).card = s.card := by
  have le : s.card ≤ r := by simpa using card_le_univ s
  rw [vacant,card_compl,card_map,card_univ,Fintype.card_coe,card_compl,Fintype.card_fin,
    Nat.sub_sub_self le]

noncomputable def sample (D : Table r J K) (j : Fin r → J) (u : Places s) :=
  ((hybrid s D).submatrix id j).map (eval (select K j u))

theorem sample_hit (u : Places s) (i : Fin r) (hi : i ∈ s) (k : Fin r) :
    sample D j u i k = D i (j k) := by
  simp [sample,hybrid,hi]

theorem sample_miss (hj : Function.Injective j) (u : Places s)
    (i : ↥(sᶜ : Finset (Fin r))) (k : Fin r) :
    sample D j u i.val k = if k = u i then 1 else 0 := by
  simp [sample,hybrid,mem_compl.mp i.property,select,i.property,hj.eq_iff]

theorem sample_kernel (hj : Function.Injective j) (u : Places s) (v : Fin r → K) :
    sample D j u *ᵥ v = 0 ↔
      (∀ i ∈ s, ∑ k, D i (j k) * v k = 0) ∧ (∀ i, v (u i) = 0) := by
  have hit (i) (hi : i ∈ s) : (sample D j u *ᵥ v) i = ∑ k, D i (j k) * v k := by
    simp [mulVec,dotProduct,sample_hit u i hi]
  have miss (i : ↥(sᶜ : Finset (Fin r))) : (sample D j u *ᵥ v) i.val = v (u i) := by
    simp [mulVec,dotProduct,sample_miss hj u i,ite_mul]
  constructor
  · intro eq
    exact ⟨fun i hi => (hit i hi).symm.trans (congrFun eq i),
      fun i => (miss i).symm.trans (congrFun eq i.val)⟩
  rintro ⟨zero,out⟩
  funext i
  by_cases hi : i ∈ s
  · exact (hit i hi).trans (zero i hi)
  let l : ↥(sᶜ : Finset (Fin r)) := ⟨i,mem_compl.mpr hi⟩
  exact (miss l).trans (out l)

theorem nonsingular {L : Type*} [Fintype L] [DecidableEq L] (A : Matrix L L K) :
    A.det ≠ 0 ↔ ∀ v, A *ᵥ v = 0 → v = 0 := by
  rw [← isUnit_iff_ne_zero,← isUnit_iff_isUnit_det,← mulVec_injective_iff_isUnit]
  refine ⟨fun inj v z => inj (z.trans (mulVec_zero _).symm),fun h v w eq => ?_⟩
  exact sub_eq_zero.mp (h (v-w) (by rw [mulVec_sub,eq,sub_self]))

end Mettapedia.Combinatorics.WitnessRigidity.GenericCompletion
