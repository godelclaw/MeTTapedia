import Mettapedia.Combinatorics.WitnessRigidity.PairGroundReward

/-!
# Exact trade-off between ground-set size and number of pairs
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PairGround
open Finset PersistentProbe
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}

variable {x y z : I} {M D N u : ℕ} {G H : Finset (Finset I)} {C : Finset I → Finset I}
variable {e : ℕ}

def paidOrder (t D k : ℕ) := min D (pivot t (D+k))

def value (t D k : ℕ) := gain t (D+k) (paidOrder t D k) + paidOrder t D k

def prices (t D k : ℕ) : Set ℕ :=
  {v | ∃ (I : Type) (G : Finset (Finset I)) (C : Finset I → Finset I),
    Rows G C t D ∧ (span G C).card + G.card*k = v}

theorem paidOrder_le (hd : t ≤ D) (k : ℕ) :
    t ≤ paidOrder t D k := by
  refine le_min hd ?_
  rw [pivot_iff]
  nlinarith

theorem Rows.reward (h : Rows G C t D) (k : ℕ) (ht : 2 ≤ t)
    (hd : cutoff t ≤ D) :
    (span G C).card + G.card*k ≤ value t D k := by
  unfold value paidOrder
  rcases le_total (pivot t (D+k)) D with hk|hk
  · rw [min_eq_right hk]
    exact h.reward_bound k ht (by omega)
  rw [min_eq_left hk,gain,Nat.add_sub_cancel_left]
  obtain ⟨j,hj,hp⟩ := crossing_reward hk
  have hh := h.reward_bound j ht (by omega)
  rw [peak,hp,gain,Nat.add_sub_cancel_left] at hh
  have he := Nat.mul_le_mul_right (k-j) h.count
  rw [Nat.mul_sub,Nat.mul_sub] at he
  have := Nat.mul_le_mul_left G.card hj
  have := Nat.mul_le_mul_left (D.choose t) hj
  omega

theorem trade (ht : 2 ≤ t) (hd : cutoff t ≤ D) (k : ℕ) :
    IsGreatest (prices t D k) (value t D k) := by
  constructor
  · have hm := paidOrder_le (by have := cutoff_large ht hd; omega : t ≤ D) k
    have hu : paidOrder t D k ≤ D := min_le_left ..
    obtain ⟨I,G,C,h,_,hc,he⟩ := construct (by omega) hm hu
    refine ⟨I,G,C,h,?_⟩
    rw [he,hc,value,gain,gain,show D+k-paidOrder t D k = D-paidOrder t D k+k by omega]
    ring
  rintro _ ⟨_,_,_,h,rfl⟩
  exact h.reward k ht hd

end

end Mettapedia.Combinatorics.WitnessRigidity.PairGround
