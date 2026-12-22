import Mettapedia.Combinatorics.WitnessRigidity.AxisActive

/-!
# An active direction of low rank for a small quadratic image
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Axis
open Finset Module Peirce
open scoped Classical

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  {P : V →ₗ[K] V →ₗ[K] V} [Fintype K] [Fintype V] [NeZero (2 : K)]

theorem active (h : ∀ a b, P a b = P b a) {w : ℕ}
    (small : let D := Fintype.card V
             #(univ.image (value P)) * (D + (D-1) * w) < D^2) :
    ∃ d : V, d ≠ 0 ∧ d ∈ (P d).range ∧ w < Fintype.card K ^ finrank K (P d).ker := by
  by_contra! p
  have t := Orbit.collision univ (value P)
  rw [card_univ,show #((univ ×ˢ univ).filter fun z : V × V => value P z.1 = value P z.2)
      = #(pairs P) from rfl,exact_count h,← add_sum_erase _ _ (mem_univ (0 : V))] at t
  have b : cost P 0 = Fintype.card V := by
    rw [← count]
    simp [solutions]
  have z : ∑ d ∈ univ.erase 0, cost P d ≤ (Fintype.card V - 1) * w := by
    rw [← card_univ,← card_erase_of_mem (mem_univ (0 : V)),← smul_eq_mul]
    apply sum_le_card_nsmul
    intro x i
    unfold cost
    split_ifs with a
    · exact p x (mem_erase.mp i).1 a
    exact Nat.zero_le _
  rw [b] at t
  exact small.not_ge (t.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left z _)))

theorem rank_test (h : ∀ a b, P a b = P b a) {r : ℕ}
    (small : let D := Fintype.card V
             let q := Fintype.card K
             #(univ.image (value P)) * (D + (D-1) * q^r) < D^2) :
    ∃ d : V, d ≠ 0 ∧ d ∈ (P d).range ∧ finrank K (P d).range + r < finrank K V := by
  obtain ⟨d,a,b,k⟩ := active (w := Fintype.card K ^ r) h small
  have t := (Nat.pow_lt_pow_iff_right (Fintype.one_lt_card)).mp k
  exact ⟨d,a,b,by have u := (P d).finrank_range_add_finrank_ker;omega⟩

local instance : NeZero (2 : ZMod 3) := ⟨by decide⟩

theorem four {U : Type*} [AddCommGroup U] [Module (ZMod 3) U] [Fintype U]
    (m : finrank (ZMod 3) U = 4) {B : U →ₗ[ZMod 3] U →ₗ[ZMod 3] U}
    (h : ∀ a b, B a b = B b a) (n : #(univ.image (value B)) ≤ 16) :
    ∃ d : U, d ≠ 0 ∧ d ∈ (B d).range ∧ finrank (ZMod 3) (B d).range ≤ 2 := by
  have t : Fintype.card U = 81 := by rw [Module.card_eq_pow_finrank (K := ZMod 3),m,ZMod.card];decide
  obtain ⟨d,i,j,k⟩ := rank_test (r := 1) h (by
    simp only [t,ZMod.card,pow_one]
    omega)
  exact ⟨d,i,j,by omega⟩

end Mettapedia.Combinatorics.WitnessRigidity.Axis
