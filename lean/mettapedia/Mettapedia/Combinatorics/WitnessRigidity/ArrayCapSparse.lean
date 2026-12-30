import Mettapedia.Combinatorics.WitnessRigidity.ArrayCapBlocks

/-!
# Exact extension when few tails dominate other tails
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayCap
open Finset
open scoped Classical

noncomputable section

open TwoFamilies ArraySpread ArrayUpgrade ArrayBand

variable {I J K : Type} {S T U : Finset I} {V A B R : Finset (Finset I)} {i j : I}
variable {u n m b k d t w p r l s q a g : ℕ}

variable [Fintype I]


def Fits (V : Finset (Finset I)) (u r : ℕ) :=
  ∃ B, V ⊆ B ∧ ArrayCovers B 2 ∧ (∀ T ∈ B, T.card ≤ u) ∧ B.card-V.card ≤ r

theorem sparse (hv : Recognizes V (k+1)) (hn : 2 ≤ Fintype.card I)
    (hr : 3 ≤ r) (ht : (sources V).card ≤ r*(k+1))
    (hf : k*(sources (project V (sources V))).card ≤ r) :
    Fits V (k+1) r := by
  obtain ⟨f,hh,hc⟩ := partition_sparse (restricted hv) (Nat.succ_pos k)
    (by simpa only [Fintype.card_coe] using ht) hf
  let A := univ.image (block f)
  have he : Repairs V A := by
    intro i j hd
    have hi := mem_sources.mpr ⟨j,hd⟩
    refine ⟨_,mem_image_of_mem _ (mem_univ (f ⟨i,hi⟩)),block_mem.mpr ⟨hi,rfl⟩,?_⟩
    intro hj
    obtain ⟨hj,hj'⟩ := block_mem.mp hj
    exact hh ⟨i,hi⟩ ⟨j,hj⟩ (project_deficit.mpr hd) hj'.symm
  have hp : Patterns (V ∪ A) := by
    refine ⟨?_,?_,?_⟩
    · intro i j _
      obtain ⟨T,ht,hT⟩ := hv.meets i j
      exact ⟨_,mem_union_left _ ht,hT⟩
    · exact repairs_iff.mp he
    intro i j _
    obtain ⟨x,hx⟩ := missed f hr i j
    exact ⟨_,mem_union_right _ (mem_image_of_mem _ (mem_univ x)),hx⟩
  refine ⟨V ∪ A,subset_union_left,hp.covers hn,?_,?_⟩
  · intro T h
    rcases mem_union.mp h with h|h
    · exact hv.small _ h
    obtain ⟨x,_,rfl⟩ := mem_image.mp h
    exact card_image_le.trans (hc x)
  have ht : A.card ≤ r := card_image_le.trans_eq (by simp)
  have := card_union_le V A
  omega

theorem coarse (hv : Recognizes V u) (hn : 2 ≤ Fintype.card I)
    (hu : 0 < u) (ht : (sources V).card+(u+2)*u ≤ r*u) :
    Fits V u r := by
  let f : I → Fin (u+1) := fun i => ⟨(cone V i).card,Nat.lt_succ_iff.mpr (cone_size hv i)⟩
  have hd (i j) (hh : Deficit V i j) : f i ≠ f j :=
    fun h => (cone_lt hv hh).ne (congrArg Fin.val h.symm)
  obtain ⟨A,ha,hw,hc⟩ := repairs_of_code (V := V) (sources V) f hu
    (by decide : 0 < 1) (t := u+1) (by simp)
    (fun i j hh => ⟨mem_sources.mpr ⟨j,hh⟩,Or.inr (hd i j hh)⟩)
  rw [one_mul] at hc
  obtain ⟨B,hs,hB,hv',hk⟩ := ArrayUpgrade.finish hv hn ha hw
  refine ⟨B,hs,hB,hv',?_⟩
  apply le_of_mul_le_mul_right _ hu
  linarith [Nat.mul_le_mul_right u (show B.card-V.card ≤ A.card+1 by omega),
    Nat.mul_le_mul_left (u+1) (Nat.sub_le u 1)]

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayCap
