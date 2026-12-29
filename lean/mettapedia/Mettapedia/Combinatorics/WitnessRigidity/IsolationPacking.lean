import Mettapedia.Combinatorics.WitnessRigidity.IsolationBundles

/-!
# Packing disjoint parity cancellations into the remaining coordinates
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Isolation
open Finset CrossRead LabelCover
open scoped Classical

noncomputable section

variable {K Y : Type*} {F : K → Finset Y} {a b u q : ℕ} {S T : Finset Y}

variable {P A B : Finset (Finset Y)} {C : Finset K}

variable [Fintype K]

def selections (P : Finset (Finset Y)) (u : ℕ) :=
  P.powerset.filter fun A => A.card ≤ u

theorem mem_selections : A ∈ selections P u ↔ A ⊆ P ∧ A.card ≤ u := by
  simp [selections]

theorem Bundles.bound (h : Bundles F C P b) (hi : IsolatesSmall F a)
    (hu : 2 * (u*b) ≤ a) : (selections P u).card ≤ 2 ^ Cᶜ.card := by
  let f (A : ↥(selections P u)) (j : ↥Cᶜ) := parity (points A.val) F j.val
  have hf : Function.Injective f := by
    intro A B he
    obtain ⟨ha,hau⟩ := mem_selections.mp A.property
    obtain ⟨hb,hbu⟩ := mem_selections.mp B.property
    have hp : parity (points A.val) F = parity (points B.val) F := by
      funext j
      by_cases hj : j ∈ C
      · rw [h.zero ha hj,h.zero hb hj]
      exact congrFun he ⟨j,mem_compl.mpr hj⟩
    have hh := Nat.add_le_add ((h.card ha).trans (Nat.mul_le_mul_right _ hau))
      ((h.card hb).trans (Nat.mul_le_mul_right _ hbu))
    rw [← two_mul] at hh
    have eq := hi.parity (hh.trans hu) hp
    apply Subtype.ext
    rw [← h.recover ha,eq,h.recover hb]
  simpa only [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] using
    Fintype.card_le_of_injective f hf

theorem Bundles.choose (h : Bundles F C P b) (hi : IsolatesSmall F a)
    (hu : 2 * (u*b) ≤ a) : P.card.choose u ≤ 2 ^ Cᶜ.card := by
  rw [← card_powersetCard]
  apply le_trans _ (h.bound hi hu)
  refine card_le_card (fun A ha => mem_selections.mpr ?_)
  exact ⟨(mem_powersetCard.mp ha).1,(mem_powersetCard.mp ha).2.le⟩

theorem power_choose {m r : ℕ} (hm : u*r ≤ m) : r^u ≤ m.choose u := by
  induction u generalizing m with
  | zero => simp
  | succ u ih =>
    by_cases hr : r = 0
    · simp [hr]
    cases m with
    | zero => rw [Nat.succ_mul] at hm;omega
    | succ m =>
      rw [Nat.succ_mul] at hm
      apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos u)
      rw [pow_succ, Nat.choose_succ_succ, add_mul, Nat.choose_succ_right_eq]
      have h := ih (m := m) (by omega)
      have hun : u ≤ m := (Nat.le_mul_of_pos_right _ (by omega : 0 < r)).trans (by omega)
      have he := Nat.mul_le_mul h (show r*(u+1) ≤ m+1 by rw [mul_comm,Nat.succ_mul];omega)
      rw [mul_assoc]
      exact he.trans_eq (by rw [← mul_add];congr 1;omega)

end

end Mettapedia.Combinatorics.WitnessRigidity.Isolation
