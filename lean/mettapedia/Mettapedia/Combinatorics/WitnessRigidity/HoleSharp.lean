import Mettapedia.Combinatorics.WitnessRigidity.HoleLocal

/-!
# Attaining the two omissions in every odd dimension
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Hole
open scoped Classical
open Finset Module Locus
variable {I : Type*} [Fintype I] [DecidableEq I]

variable {S : Finset (Cube I)} {r : ℕ}

omit [DecidableEq I] in
theorem parity_product (x y : Cube I) : parity x * parity y = (-1)^#(changes x y) := by
  rw [parity,parity,← prod_mul_distrib]
  have e : (-1:F)^#(changes x y) = ∏ _i ∈ changes x y, (-1:F) := (prod_const _).symm
  rw [e,changes,prod_filter]
  apply prod_congr rfl
  intro i _
  cases a : x i <;> cases b : y i <;> simp [sign,a,b]

omit [DecidableEq I] in
theorem parity_odd (x y : Cube I) : parity x ≠ parity y ↔ Odd #(changes x y) := by
  have sq : parity y * parity y = 1 := by rw [parity_product]; simp [changes]
  have e : parity x ≠ parity y ↔ parity x * parity y ≠ 1 := by
    rw [← sq,ne_eq,ne_eq,mul_left_inj' (parity_ne y)]
  rw [e,parity_product]
  rcases Nat.even_or_odd #(changes x y) with h|h
  · rw [h.neg_one_pow]
    simp [← Nat.not_even_iff_odd,h]
  rw [h.neg_one_pow]
  exact iff_of_true (by decide) h

/-- Each word may choose its own omitted word of opposite parity. -/
theorem cover (m : Fintype.card I = 2*r+1)
    (h : ∀ x ∈ S, ∃ z ∉ S, parity x ≠ parity z) : Local S r := by
  apply local_iff.mpr
  intro x t
  obtain ⟨z,a,b⟩ := h x t
  obtain ⟨L,ok⟩ := odd_mask m (changes x z) ((parity_odd x z).mp b)
  refine ⟨L,fun y u zero => ?_⟩
  rcases (ok _ (mask_binary _)).mp zero with e|e
  · exact mask_eq (x := x) (by rw [e]; simp [changes,mask,funext_iff])
  exact False.elim (a ((mask_eq e) ▸ u))

theorem opposite (m : Fintype.card I = 2*r+1) {y z : Cube I}
    (a : y ∉ S) (b : z ∉ S) (ne : parity y ≠ parity z) : Local S r := by
  apply cover m
  intro x _
  by_cases e : parity x = parity y
  · exact ⟨z,b,e.symm ▸ ne⟩
  exact ⟨y,a,e⟩

theorem sharp (m : Fintype.card I = 2*r+1) (pos : 0 < r) :
    (∃ S : Finset (Cube I), Local S r ∧ #S + 2 = 2 ^ Fintype.card I) ∧
    ∀ S : Finset (Cube I), Local S r → #S + 2 ≤ 2 ^ Fintype.card I := by
  refine ⟨?_,fun _ a => a.bound (by omega) (by omega)⟩
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card I)
  let y : Cube I := fun _ => false
  let z := toggle y i
  have ne : parity y ≠ parity z := by
    rw [show parity z = -parity y from toggle_sign y i]
    exact (by decide : ∀ t : F, t ≠ 0 → t ≠ -t) _ (parity_ne y)
  have neq : y ≠ z := mt (congrArg parity) ne
  refine ⟨({y,z} : Finset (Cube I))ᶜ,opposite m (by simp) (by simp) ne,?_⟩
  have l := card_le_univ ({y,z} : Finset (Cube I))
  rw [card_compl,card_pair neq]
  rw [card_pair neq] at l
  rw [Nat.sub_add_cancel l]
  simp [Cube]

end Mettapedia.Combinatorics.WitnessRigidity.Hole
