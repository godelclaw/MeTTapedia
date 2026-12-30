import Mettapedia.Combinatorics.WitnessRigidity.SelectiveBankCount

/-!
# Rare outcomes in many coordinates and dense Cartesian powers
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SelectiveBank
open Finset
open scoped Classical

noncomputable section

variable {A U : Type*} [Fintype A] [Fintype U] {m b g : ℕ}

variable [DecidableEq A]

def cluster [DecidableEq U] (g : ℕ) (T : Finset U) : Finset (A → U) :=
  univ.filter (fun f => g ≤ (univ.filter fun i => f i ∈ T).card)

theorem cluster_bound [DecidableEq U] (g : ℕ) (T : Finset U) (h : m*T.card ≤ Fintype.card U) :
    m^g * (cluster (A := A) g T).card ≤
      2^Fintype.card A * Fintype.card (A → U) := by
  let V := (univ : Finset A).powersetCard g
  have he : cluster g T ⊆ V.biUnion (fun S => require S T) := by
    intro f hf
    obtain ⟨S,hs,hc⟩ := exists_subset_card_eq (mem_filter.mp hf).2
    exact mem_biUnion.mpr ⟨S,mem_powersetCard.mpr ⟨subset_univ _,hc⟩,
      mem_require.mpr fun i hi => (mem_filter.mp (hs hi)).2⟩
  have hh (S) (hs : S ∈ V) : m^g * (require S T).card ≤ Fintype.card (A → U) := by
    simpa only [(mem_powersetCard.mp hs).2] using require_scaled S T h
  have hv : V.card ≤ 2^Fintype.card A := by
    rw [← card_univ,← card_powerset]
    exact card_le_card (fun _ hs => mem_powerset.mpr (mem_powersetCard.mp hs).1)
  exact (Nat.mul_le_mul_left _ (card_le_card he)).trans
    ((scaled_union V (fun S => require S T) hh).trans (Nat.mul_le_mul_right _ hv))

def faces (h : ℕ) (D : Finset U) :=
  Fintype.piFinset (fun _ : Fin h => D)

omit [Fintype U] in
theorem faces_card (h : ℕ) (D : Finset U) :
    (faces h D).card = D.card^h := by
  simp [faces,Fintype.card_piFinset]

theorem face_scale (D : Finset U) (h : ℕ) (a : ℕ)
    (hd : a*D.card ≤ Fintype.card U) :
    a^h * (faces h D).card ≤ Fintype.card (Fin h → U) := by
  rw [faces_card,Fintype.card_fun,Fintype.card_fin,← mul_pow]
  exact Nat.pow_le_pow_left hd _

theorem face_fraction (D : Finset U) (h : ℕ) (a : ℕ)
    (hd : Fintype.card U ≤ a*D.card) :
    Fintype.card (Fin h → U) ≤ a^h * (faces h D).card := by
  rw [faces_card,Fintype.card_fun,Fintype.card_fin,← mul_pow]
  exact Nat.pow_le_pow_left hd _

end

end Mettapedia.Combinatorics.WitnessRigidity.SelectiveBank
