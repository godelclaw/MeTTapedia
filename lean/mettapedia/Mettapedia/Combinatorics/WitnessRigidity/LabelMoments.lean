import Mettapedia.Combinatorics.WitnessRigidity.CrossReadReader

/-!
# Counting represented labels with only two moment hypotheses
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LabelCover
open Finset CrossRead
open scoped Classical

noncomputable section

variable {Ω Y L : Type*}

def tick (p : Prop) : ℕ := if p then 1 else 0

@[simp] theorem tick_true {p : Prop} (hp : p) : tick p = 1 := by simp [tick,hp]
@[simp] theorem tick_false {p : Prop} (hp : ¬ p) : tick p = 0 := by simp [tick,hp]

theorem tick_and (p q : Prop) : tick (p ∧ q) = tick p * tick q := by
  by_cases h : p <;> simp [h]

theorem tick_mono {p q : Prop} (h : p → q) : tick p ≤ tick q := by
  by_cases hp : p
  · rw [tick_true hp,tick_true (h hp)]
  · rw [tick_false hp]; exact Nat.zero_le _

variable [Fintype Ω] {g : Ω → Y → L} {t : ℕ}

/-- Write the alphabet scale as t + 1. Only collisions at the same
specified label need a pair bound. -/
structure Regular (g : Ω → Y → L) (t : ℕ) : Prop where
  one : ∀ y a, (t+1) * (∑ w, tick (g w y = a)) = Fintype.card Ω
  two : ∀ y z, y ≠ z → ∀ a,
    (t+1)^2 * (∑ w, tick (g w y = a) * tick (g w z = a)) ≤ Fintype.card Ω

def hits (g : Ω → Y → L) (S : Finset Y) (a : L) (w : Ω) :=
  ∑ y ∈ S, tick (g w y = a)

omit [Fintype Ω] in
theorem no_hits {S : Finset Y} {a : L} {w : Ω} :
    hits g S a w = 0 ↔ ∀ y ∈ S, g w y ≠ a := by
  simp [hits,tick]

namespace Regular

variable (h : Regular g t) (S : Finset Y) (a : L)
include h

theorem first :
    (t+1) * (∑ w, hits g S a w) = S.card * Fintype.card Ω := by
  unfold hits
  rw [sum_comm,mul_sum]
  simp_rw [h.one]
  simp

theorem joint (y z : Y) :
    (t+1)^2 * (∑ w, tick (g w y = a) * tick (g w z = a)) ≤
      (1 + tick (y = z) * t) * Fintype.card Ω := by
  by_cases he : y = z
  · subst z
    have hu (w : Ω) : tick (g w y = a) * tick (g w y = a) = tick (g w y = a) := by
      by_cases hw : g w y = a <;> simp [hw]
    simp_rw [hu]
    rw [sq,mul_assoc,h.one,tick_true trivial,one_mul,Nat.add_comm t 1]
  · simpa [he] using h.two y z he a

theorem row {y : Y} (hy : y ∈ S) :
    (t+1)^2 * (∑ w, tick (g w y = a) * hits g S a w) ≤
      (S.card+t) * Fintype.card Ω := by
  simp_rw [hits,mul_sum]
  rw [sum_comm]
  simp_rw [← mul_sum]
  rw [mul_sum]
  apply le_trans (sum_le_sum (s := S) fun z _ => h.joint a y z)
  rw [← sum_mul,sum_add_distrib,← sum_mul]
  simp [tick,hy]

theorem second :
    (t+1)^2 * (∑ w, hits g S a w ^ 2) ≤ S.card * (S.card+t) * Fintype.card Ω := by
  have he (w : Ω) : hits g S a w ^ 2 =
      ∑ y ∈ S, tick (g w y = a) * hits g S a w := by
    rw [← sum_mul,sq]; rfl
  simp_rw [he]
  rw [sum_comm,mul_sum]
  apply le_trans (sum_le_sum fun _ hy => h.row S a hy)
  simp [mul_assoc]

end Regular

end

end Mettapedia.Combinatorics.WitnessRigidity.LabelCover
