import Mettapedia.Combinatorics.WitnessRigidity.JointRankBudgets

/-!
# Explicit capacity for unrestricted and bounded ambiguity
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.JointRank
open Matrix Finset
open scoped Classical

variable {I : Type*} [Fintype I] [DecidableEq I]

omit [Fintype I] in
theorem with_empty {F : Finset (Finset I)} (h : ∅ ∈ F) (r : I → ℕ) :
    weight F r + 1 = ∑ s ∈ F, ∏ i ∈ s, r i := by
  have one : (1:ℕ) = ∑ s ∈ F, if s = ∅ then 1 else 0 := by simp [h]
  rw [weight,one,← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  by_cases e : s = ∅ <;> simp [e]

theorem unrestricted (r : I → ℕ) :
    weight (univ : Finset I).powerset r + 1 = ∏ i, (1 + r i) := by
  rw [with_empty (by simp),prod_one_add]

def limited (I : Type*) [Fintype I] (d : ℕ) : Finset (Finset I) :=
  (univ : Finset I).powerset.filter fun s => s.card ≤ d

omit [DecidableEq I] in
theorem downward (d : ℕ) : Downward (limited I d) := by
  intro s hs t sub
  simp only [limited,mem_filter,mem_powerset,subset_univ,true_and] at *
  exact (card_le_card sub).trans hs

def bill (n d r : ℕ) :=
  ∑ j ∈ range (n+1), if j ≤ d then n.choose j * r^j else 0

theorem limited_weight (d r : ℕ) :
    weight (limited I d) (fun _ => r) + 1 = bill (Fintype.card I) d r := by
  rw [with_empty (by simp [limited]),limited,sum_filter]
  simp only [prod_const]
  rw [sum_powerset_apply_card (fun k => if k ≤ d then r^k else 0)]
  simp [bill,mul_ite]

omit [DecidableEq I] in
theorem cover_iff {X Y : Type*} (d : ℕ) (S : I → X → Y → Prop) :
    Covers (limited I d) S ↔ ∀ x y, (univ.filter fun i => S i x y).card ≤ d := by
  simp only [Covers,limited,mem_filter,mem_powerset,subset_univ,true_and]
  constructor
  · intro h x y
    exact h x y _ (fun i hi => (mem_filter.mp hi).2)
  intro h x y s ok
  exact (card_le_card fun i hi => mem_filter.mpr ⟨mem_univ i,ok i hi⟩).trans (h x y)

end Mettapedia.Combinatorics.WitnessRigidity.JointRank
