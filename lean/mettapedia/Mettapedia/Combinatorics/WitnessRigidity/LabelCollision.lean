import Mettapedia.Combinatorics.WitnessRigidity.LabelBank

/-!
# Deletion estimates from pair collisions alone
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LabelCover
open Finset CrossRead
open scoped Classical

noncomputable section

variable {Ω Y L : Type*} [Fintype Ω] [Fintype L] {g : Ω → Y → L} {t : ℕ}

/-- Only the average count of equal labels is constrained. The
individual label frequencies need not be uniform. -/
def Collisions (g : Ω → Y → L) :=
  ∀ y z, y ≠ z → Fintype.card L * (∑ w, tick (g w y = g w z)) ≤ Fintype.card Ω

theorem Regular.collisions (h : Regular g t) (hq : Fintype.card L = t+1) :
    Collisions g := by
  intro y z he
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos t)
  have hh := sum_le_sum (s := univ) (fun a _ => h.two y z he a)
  rw [← mul_sum,sum_comm,sum_const,card_univ,smul_eq_mul,hq] at hh
  have hc (w : Ω) : (∑ a, tick (g w y = a) * tick (g w z = a)) = tick (g w y = g w z) := by
    simp [tick,eq_comm]
  simp_rw [hc] at hh
  rw [hq,← mul_assoc,← sq]
  exact hh

def squares (f : L → ℕ) := ∑ a, (f a)^2

omit [Fintype Ω] in
theorem hit_total (g : Ω → Y → L) (S : Finset Y) (w : Ω) :
    (∑ a, hits g S a w) = S.card := by
  unfold hits
  rw [sum_comm]
  simp [tick]

omit [Fintype Ω] in
theorem squares_eq (g : Ω → Y → L) (S : Finset Y) (w : Ω) :
    squares (fun a => hits g S a w) = ∑ y ∈ S, ∑ z ∈ S, tick (g w y = g w z) := by
  simp only [squares,sq,hits,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun z _ => by simp [tick,eq_comm]

theorem Collisions.bound (h : Collisions g) (hq : Fintype.card L = t+1) (S : Finset Y) :
    (t+1) * (∑ w, squares (fun a => hits g S a w)) ≤ S.card * (S.card+t) * Fintype.card Ω := by
  have he (y z : Y) : (t+1) * (∑ w, tick (g w y = g w z)) ≤
      (1 + tick (y = z) * t) * Fintype.card Ω := by
    by_cases hz : y = z
    · simp [hz,Nat.add_comm]
    · simpa [hz,hq] using h y z hz
  simp_rw [squares_eq]
  rw [sum_comm,mul_sum,mul_assoc]
  have hr (y : Y) (hy : y ∈ S) :
      (t+1) * (∑ w, ∑ z ∈ S, tick (g w y = g w z)) ≤ (S.card+t)*Fintype.card Ω := by
    rw [sum_comm,mul_sum]
    apply le_trans (sum_le_sum (s := S) fun z _ => he y z)
    rw [← sum_mul,sum_add_distrib,← sum_mul]
    simp [tick,hy]
  exact (sum_le_sum hr).trans_eq (by simp)

end

end Mettapedia.Combinatorics.WitnessRigidity.LabelCover
