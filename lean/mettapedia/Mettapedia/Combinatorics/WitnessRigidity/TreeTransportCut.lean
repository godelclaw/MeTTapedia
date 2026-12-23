import Mettapedia.Combinatorics.WitnessRigidity.TreeTransportSwap

/-!
# Stable plans attain the exact cost of a binary distinction

The two sides may use different readings. No positive flow may disagree
in both directions.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.TreeTransport
open Finset JointTest
open scoped Classical


variable {X Y : Type*} {s : X → Prop} {t : Y → Prop} {π : X × Y → ℝ}

def split (s : X → Prop) (t : Y → Prop) (x : X) (y : Y) : ℝ :=
  mismatch s t (x,y)

theorem split_prefers (x : X) (y : Y) (u : X) (v : Y) :
    Prefers (split s t) x y u v ↔ (s x ↔ t y) ∧ (s u ↔ t v) ∧ ¬ (s x ↔ s u) := by
  by_cases hx : s x <;> by_cases hu : s u <;> by_cases hy : t y <;> by_cases hv : t v <;>
    norm_num [Prefers,split,mismatch,hx,hu,hy,hv]

def OneWay (π : X × Y → ℝ) (s : X → Prop) (t : Y → Prop) : Prop :=
  ∀ x y, 0 < π (x,y) → t y → s x

theorem Stable.oneWay (h : Stable π (split s t)) :
    OneWay π s t ∨ OneWay (fun z => π z.swap) t s := by
  by_cases he : OneWay π s t
  · exact .inl he
  unfold OneWay at he
  push Not at he
  obtain ⟨x,y,hxy,hy,hx⟩ := he
  right
  intro v u huv hu
  by_contra hv
  apply h x y u v hxy huv
  rw [split_prefers]
  simp [hx,hy,hu,hv]

variable [Fintype X] [Fintype Y] {p : X → ℝ} {q : Y → ℝ}

theorem split_bounds (hj : Joint p q π) (s : X → Prop) (t : Y → Prop) :
    |mean p (bit s) - mean q (bit t)| ≤ cost π (split s t) := by
  rw [← hj.left,← hj.right,← mean_sub, cost, abs_le]
  constructor
  · rw [neg_le]
    have h := mean_mono (X := X × Y) hj.nn
      (f := (fun z : X × Y => bit t z.2) - (fun z : X × Y => bit s z.1))
      (g := Function.uncurry (split s t)) (by
        rintro ⟨x,y⟩
        by_cases hx : s x <;> by_cases hy : t y <;> norm_num [bit,split,mismatch,hx,hy])
    rw [mean_sub] at h ⊢
    linarith
  apply mean_mono hj.nn
  rintro ⟨x,y⟩
  by_cases hx : s x <;> by_cases hy : t y <;> norm_num [bit,split,mismatch,hx,hy]

theorem OneWay.cost_eq (h : OneWay π s t) (hj : Joint p q π) :
    cost π (split s t) = mean p (bit s) - mean q (bit t) := by
  rw [← hj.left, ← hj.right, ← mean_sub]
  apply sum_congr rfl
  rintro ⟨x,y⟩ _
  rcases (hj.nn (x,y)).eq_or_lt with he | hp
  · simp [← he]
  have hi := h x y hp
  by_cases hx : s x <;> by_cases hy : t y <;> simp_all [bit,split,mismatch]

theorem Stable.split_cost (h : Stable π (split s t)) (hj : Joint p q π) :
    cost π (split s t) = |mean p (bit s) - mean q (bit t)| := by
  apply le_antisymm _ (split_bounds hj s t)
  rcases h.oneWay with h | h
  · rw [h.cost_eq hj]
    exact le_abs_self _
  rw [abs_sub_comm]
  apply le_trans _ (le_abs_self _)
  rw [← h.cost_eq hj.flip]
  apply le_of_eq
  simp only [cost,mean,Fintype.sum_prod_type, Function.uncurry, split,mismatch,Prod.swap_prod_mk]
  rw [sum_comm]
  simp_rw [iff_comm (a := s _) (b := t _)]

theorem Stable.best_split (h : Stable π (split s t)) (hj : Joint p q π) :
    Best p q π (split s t) := by
  intro ρ hρ
  rw [h.split_cost hj]
  exact split_bounds hρ s t


end Mettapedia.Combinatorics.WitnessRigidity.TreeTransport
