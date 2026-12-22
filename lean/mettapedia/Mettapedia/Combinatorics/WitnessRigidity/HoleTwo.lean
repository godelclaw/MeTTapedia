import Mettapedia.Combinatorics.WitnessRigidity.HoleAlternating

/-!
# Two missing words for Boolean point indicators of deficient degree
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Hole
open scoped Classical
open Finset Module Locus
variable {I : Type*} [Fintype I] [DecidableEq I]

def toggle (x : Cube I) (i : I) := Function.update x i (!x i)

theorem toggle_sign (x : Cube I) (i : I) : parity (toggle x i) = -parity x := by
  unfold parity
  rw [← prod_erase_mul _ _ (mem_univ i),← prod_erase_mul univ (sign x) (mem_univ i)]
  have e : ∏ j ∈ univ.erase i, sign (toggle x i) j = ∏ j ∈ univ.erase i, sign x j := by
    refine prod_congr rfl fun j t => ?_
    simp [sign,toggle,(mem_erase.mp t).1]
  rw [e]
  have s : sign (toggle x i) i = -sign x i := by
    simp [sign,toggle]
    cases x i <;> simp
  rw [s,mul_neg]

theorem same_sign (big : 1 < Fintype.card I) (y : Cube I) :
    ∃ x : Cube I, x ≠ y ∧ parity x = parity y := by
  have := Fintype.one_lt_card_iff_nontrivial.mp big
  obtain ⟨i,j,n⟩ := exists_pair_ne I
  refine ⟨toggle (toggle y i) j,?_,by rw [toggle_sign,toggle_sign,neg_neg]⟩
  intro e
  have s := congrFun e i
  simp [toggle,n] at s

def BooleanTests (S : Finset (Cube I)) (d : ℕ) :=
  ∀ x ∈ S, ∃ f ∈ space sign (Bit I) d,
    (∀ y, f y = 0 ∨ f y = 1) ∧ ∀ y ∈ S, f y = if y = x then 1 else 0

variable {S : Finset (Cube I)} {d : ℕ}

/-- A single omitted value cannot absorb the alternating sum. -/
theorem two (big : 1 < Fintype.card I) (small : d < Fintype.card I)
    (test : BooleanTests S d) : #S + 2 ≤ 2 ^ Fintype.card I := by
  have all : Fintype.card (Cube I) = 2 ^ Fintype.card I := by simp [Cube]
  have le := card_le_univ S
  rw [← all]
  by_contra! p
  have one : #(Sᶜ) ≤ 1 := by rw [card_compl]; omega
  obtain ⟨y,h⟩ : ∃ y : Cube I, ∀ x, x ≠ y → x ∈ S := by
    rcases (Sᶜ).eq_empty_or_nonempty with z|⟨y,a⟩
    · exact ⟨fun _ => false,fun x _ => by
        by_contra r
        exact notMem_empty x (z ▸ mem_compl.mpr r)⟩
    exact ⟨y,fun x n => by
      by_contra r
      exact n (card_le_one.mp one x (mem_compl.mpr r) y a)⟩
  obtain ⟨x,n,s⟩ := same_sign big y
  obtain ⟨f,t,b,u⟩ := test x (h x n)
  have e := cancel small t
  rw [← sum_erase_add _ _ (mem_univ y)] at e
  have r : ∑ z ∈ univ.erase y, parity z * f z = parity x := by
    rw [sum_eq_single_of_mem x (mem_erase.mpr ⟨n,mem_univ _⟩)]
    · simp [u x (h x n)]
    intro z a ne
    simp [u z (h z (mem_erase.mp a).1),ne]
  rw [r,s] at e
  exact (by decide : ∀ a c : F, a ≠ 0 → c = 0 ∨ c = 1 → a+a*c ≠ 0)
    _ _ (parity_ne y) (b y) e

end Mettapedia.Combinatorics.WitnessRigidity.Hole
