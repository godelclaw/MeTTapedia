import Mettapedia.Combinatorics.WitnessRigidity.SubsetABPStates

/-!
# Exact out-degree and edge count
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SubsetABP
open Finset EdgeWidth CutChain PermutationCuts
open scoped Classical

variable {K : Type*} [Field K] {n : ℕ}

noncomputable section

theorem degree (w : Weight K n) {k : ℕ} (s : Node n k) :
    ((machine w).out k s).card = n-k := by
  let R := s.valᶜ
  have g : R.card = n-k := by rw [card_compl,Fintype.card_fin,count]
  rw [← g]
  symm
  have sub (j) (h : j ∈ R) : insert j s.val ∈ powersetCard (k+1) univ :=
    mem_powersetCard.mpr ⟨subset_univ _, by rw [card_insert_of_notMem (mem_compl.mp h),count]⟩
  apply card_bij (fun j h => (⟨insert j s.val,sub j h⟩ : Node n (k+1)))
  · intro j h
    exact mem_filter.mpr ⟨mem_univ _,subset_insert _ _⟩
  · intro j a l _ e
    have d : insert j s.val = insert l s.val := congrArg Subtype.val e
    exact (mem_insert.mp (d ▸ mem_insert_self j s.val)).resolve_right (mem_compl.mp a)
  intro t ht
  change t ∈ (univ : Finset (Node n (k+1))).filter (fun u => s.val ⊆ u.val) at ht
  have f := (mem_filter.mp ht).2
  obtain ⟨j,e⟩ := card_eq_one.mp (show (t.val \ s.val).card = 1 by
    rw [card_sdiff_of_subset f,count,count,Nat.add_sub_cancel_left])
  have v := sdiff_union_of_subset f
  rw [e,singleton_union] at v
  have a : j ∈ t.val \ s.val := by rw [e]; exact mem_singleton_self _
  exact ⟨j,mem_compl.mpr (mem_sdiff.mp a).2,Subtype.ext v⟩

theorem edges (w : Weight K n) (k : ℕ) :
    (machine w).edges k = n.choose k * (n-k) := by
  have d : ∀ s : (machine w).State k, ((machine w).out k s).card = n-k := degree w
  rw [Program.edges,← states w k]
  simp_rw [d,sum_const,card_univ,smul_eq_mul,Program.size]

theorem cost (w : Weight K n) : (machine w).cost = n*2^(n-1) := by
  simp_rw [Program.cost,edges,Program.aggregate]

end

end Mettapedia.Combinatorics.WitnessRigidity.SubsetABP
