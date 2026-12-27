import Mettapedia.Combinatorics.WitnessRigidity.SubsetABPStates

/-!
# The positions read, their letters and the prefix weight
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SubsetABP
open Finset EdgeWidth CutChain PermutationCuts
open scoped Classical

variable {K : Type*} [Field K] {n : ℕ}

noncomputable section

variable {k : ℕ}

def seen (x : Fin n → Fin n) (k : ℕ) := (front n k).image x

def weight (w : Weight K n) (x : Fin n → Fin n) (k : ℕ) :=
  ∏ i ∈ front n k, w (seen x i.val) (x i)

theorem begin_empty (n : ℕ) : front n 0 = ∅ := by ext i; simp [front]

theorem complete (n : ℕ) : front n n = univ := by ext i; simp [front]

theorem step (h : k < n) :
    front n (k+1) = insert ⟨k,h⟩ (front n k) := by
  ext i
  simp [front,Fin.ext_iff]
  omega

theorem update (x : Fin n → Fin n) (h : k < n) :
    seen x (k+1) = insert (x ⟨k,h⟩) (seen x k) := by
  rw [seen,step h,image_insert]
  rfl

theorem product (w : Weight K n) (x : Fin n → Fin n) (h : k < n) :
    weight w x (k+1) = weight w x k * w (seen x k) (x ⟨k,h⟩) := by
  rw [weight,step h,prod_insert (by simp [front]),mul_comm]
  rfl

theorem enough (x : Fin n → Fin n) (h : k < n) (v : Node n (k+1))
    (p : seen x (k+1) = v.val) : (seen x k).card = k := by
  have b : (seen x k).card ≤ k := card_image_le.trans (front_card h.le).le
  have a := count v
  rw [← p,update x h] at a
  exact le_antisymm b (Nat.le_of_succ_le_succ (a.ge.trans (card_insert_le _ _)))

end

end Mettapedia.Combinatorics.WitnessRigidity.SubsetABP
