import Mettapedia.Combinatorics.WitnessRigidity.OrderDisclosureError

/-!
# An exact expected-cost bound for adaptive price tests
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.OrderDisclosure
open Finset DecisionObserver ObserverDensity
open scoped Classical

variable {I : Type*} [Fintype I]

noncomputable section

open JointTest

variable {X : Type*} [Fintype X] {q : X → ℝ} {D : X → Tree I}
  {R : (I → ℝ) → Prop} {α β : ℝ} {ε : I → ℝ} {s : Finset I}

def expected (q : X → ℝ) (D : X → Tree I) (ε : I → ℝ) :=
  mean q (fun x => Tree.reads ε (D x))

theorem count_hits (T : Tree I) (R : (I → ℝ) → Prop) (h : Allowed ε) :
    ∑ s ∈ shapes R, probed s T ≤ (Tree.reads ε T : ℝ) := by
  simp only [probed,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have hh : (shapes R).filter (fun s => s ∈ hits T) ⊆ hits T :=
    fun _ hi => (mem_filter.mp hi).2
  exact_mod_cast (card_le_card hh).trans (card_image_le.trans (Tree.yes h T).2)

theorem expected_lower (hq : Law q) (ha : Accurate q D R α β) (hr : Stable R)
    (hε : R ε) (hp : ∀ i, 0 ≤ ε i) (hy : Allowed ε) :
    (shapes R).card * (1 - α - β) ≤ expected q D ε := by
  rw [← nsmul_eq_mul,← sum_const]
  apply le_trans (sum_le_sum (fun s hs =>
    coverage (s := s) hq ha hr (mem_filter.mp hs).2 hε hp hy))
  simp only [expected,mean]
  rw [sum_comm]
  apply sum_le_sum
  intro x _
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (count_hits _ _ hy) (hq.nn x)

def coins (α β : ℝ) : Option Bool → ℝ
  | none => 1 - α - β
  | some false => α
  | some true => β

theorem law_coins (ha : 0 ≤ α) (hb : 0 ≤ β) (hab : α + β ≤ 1) : Law (coins α β) := by
  constructor
  · rintro (_|(_|_)) <;> simp only [coins] <;> linarith
  simp [Fintype.sum_option,coins]
  ring

def lottery (T : Tree I) : Option Bool → Tree I
  | none => T
  | some b => Tree.stop b

theorem cost_lottery (α β : ℝ) (T : Tree I) (ε : I → ℝ) :
    expected (coins α β) (lottery T) ε = (Tree.reads ε T : ℝ) * (1 - α - β) := by
  simp [expected,mean,lottery,coins,Fintype.sum_option,Tree.reads,mul_comm]

theorem chance (α β : ℝ) (T : Tree I) (ε : I → ℝ) :
    acceptance (coins α β) (lottery T) ε =
      if Tree.run ε T then 1 - α else β := by
  simp [acceptance,mean,lottery,coins,Fintype.sum_option,score,Tree.run]
  by_cases he : Tree.run ε T = true <;> simp [he]

theorem sharp (hr : Stable R) (ha : 0 ≤ α) (hb : 0 ≤ β) (hab : α + β ≤ 1) :
    ∃ D : Option Bool → Tree I, Law (coins α β) ∧ Accurate (coins α β) D R α β ∧
      (∀ ε, expected (coins α β) D ε ≤ (shapes R).card * (1 - α - β)) ∧
      (∀ ε, R ε → (∀ i, 0 ≤ ε i) → Allowed ε →
        expected (coins α β) D ε = (shapes R).card * (1 - α - β)) := by
  obtain ⟨T,ht⟩ := Tree.compile (menu R) (upper R).1
  have he : Accurate (coins α β) (lottery T) R α β := by
    intro ε hε hp
    have hh := (ht ε).1.trans ((upper R).2 ε hε hp)
    rw [chance]
    by_cases h : Allowed ε
    · simp [hh.mpr h,h]
    simp [mt hh.mp h,h]
  have hl (η : I → ℝ) : expected (coins α β) (lottery T) η ≤
      (shapes R).card * (1 - α - β) := by
    rw [cost_lottery,← exact_size R hr]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (ht η).2) (by linarith)
  have hc := law_coins ha hb hab
  exact ⟨_,hc,he,hl,fun η hη hp hy =>
    le_antisymm (hl η) (expected_lower hc he hr hη hp hy)⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.OrderDisclosure
