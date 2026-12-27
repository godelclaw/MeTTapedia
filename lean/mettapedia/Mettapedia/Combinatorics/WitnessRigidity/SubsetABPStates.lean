import Mettapedia.Combinatorics.WitnessRigidity.EdgeWidthCost

/-!
# Subset states with arbitrary history-set weights
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SubsetABP
open Finset EdgeWidth CutChain PermutationCuts
open scoped Classical

variable {K : Type*} [Field K] {n : ℕ}

noncomputable section

abbrev Node (n k : ℕ) := ↥(powersetCard k (univ : Finset (Fin n)))

abbrev Weight (K : Type*) (n : ℕ) := Finset (Fin n) → Fin n → K

def machine (w : Weight K n) : Program K (Fin n) n where
  State k := Node n k
  finite _ := inferInstance
  out _ s := univ.filter (fun t => s.val ⊆ t.val)
  label _ s t j := if t.val = insert j s.val then w s.val j else 0
  start _ := 1
  read _ := 1

variable {k : ℕ}

theorem count (u : Node n k) : u.val.card = k :=
  (mem_powersetCard.mp u.property).2

theorem states (w : Weight K n) (k : ℕ) : (machine w).size k = n.choose k := by
  change Fintype.card (Node n k) = _
  rw [Fintype.card_coe,card_powersetCard,card_fin]

theorem vertices (w : Weight K n) : (machine w).vertices = 2^n := by
  simp_rw [Program.vertices,states,Nat.sum_range_choose]

theorem next (w : Weight K n) (s : Node n k) (t : Node n (k+1)) (j : Fin n) :
    (machine w).move k s t j = if t.val = insert j s.val then w s.val j else 0 := by
  by_cases a : t.val = insert j s.val
  · have g : s.val ⊆ t.val := by rw [a]; exact subset_insert _ _
    have e : t ∈ (machine w).out k s := mem_filter.mpr ⟨mem_univ _,g⟩
    unfold Program.move
    exact ite_eq_left e
  simp [machine,Program.move,a]

end

end Mettapedia.Combinatorics.WitnessRigidity.SubsetABP
