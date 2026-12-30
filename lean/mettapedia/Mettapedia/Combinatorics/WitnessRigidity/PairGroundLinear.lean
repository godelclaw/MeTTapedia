import Mettapedia.Combinatorics.WitnessRigidity.PairGroundSupport

/-!
# A linear bound for the union of first entries at high capacity
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PairGround
open Finset PersistentProbe
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}

variable {x y z : I} {M D N u : ℕ} {G H : Finset (Finset I)} {C : Finset I → Finset I}

def unit (t : ℕ) := 16 * norm t
def width (t : ℕ) := (unit t)^t * t.factorial
def cost (t : ℕ) := 2 * (1+charge t) * width t

structure Scale (t b D : ℕ) : Prop where
  positive : 1 ≤ t
  start : t+1 ≤ b
  low : 8 * norm t * b ≤ D
  high : D ≤ unit t * b
  enough : 2 * (1+charge t) * t ≤ b

theorem Scale.le (h : Scale t b D) : 4*(t+1) ≤ D := by
  have := norm_pos t
  have := Nat.mul_le_mul_right b (show 4 ≤ 8*norm t by omega)
  have := h.low
  have := h.start
  omega

theorem Scale.small (h : Scale t b D) : 2*norm t*(t+2*b) ≤ D :=
  le_trans (by nlinarith [Nat.mul_le_mul_left (norm t) h.start]) h.low

theorem scale_exists (ht : 1 ≤ t) (N : ℕ) :
    ∃ n, ∀ D ≥ n, ∃ b ≥ N, Scale t b D := by
  let c := 8 * norm t
  have hc : 0 < c := Nat.mul_pos (by decide) (norm_pos _)
  let m := N + (t+1) + 2*(1+charge t)*t
  refine ⟨m*c,fun D hd => ?_⟩
  let b := D/c
  have hb : m ≤ b := (Nat.le_div_iff_mul_le hc).mpr hd
  have hu : D < (b+1)*c := by
    by_contra! hh
    have := (Nat.le_div_iff_mul_le hc).mpr hh
    exact Nat.not_succ_le_self b this
  have hs : b+1 ≤ 2*b := by unfold m at hb; omega
  have hh : D ≤ unit t*b := by
    refine hu.le.trans ((Nat.mul_le_mul_right _ hs).trans ?_)
    unfold c unit
    exact le_of_eq (by ring)
  unfold m at hb
  exact ⟨b,by omega,ht,by omega,Nat.mul_div_le D c,hh,by omega⟩

theorem Rows.linear (h : Rows G C t D) (hs : Scale t b D)
    (hl : loss G C t D ≤ (core G).card) :
    (core G).card ≤ 2 * width t * b ∧ (bad G C b).card ≤ cost t := by
  have hb : 0 < b := (Nat.succ_pos t).trans_le hs.start
  exact absorb (h.support hs.positive hb hs.high)
    ((h.bad_le hs.positive hs.le hs.small).trans (Nat.mul_le_mul_left _ hl)) hs.enough hb

theorem Rows.span_le (h : Rows G C t D) (hs : Scale t b D)
    (hu : ∀ A ∈ G, C A ⊆ core G) (hl : loss G C t D ≤ (core G).card) :
    (span G C).card ≤ 2 * width t * b := by
  apply le_trans _ (h.linear hs hl).1
  apply card_le_card
  intro i hi
  obtain ⟨A,ha,hx⟩ := mem_biUnion.mp hi
  exact union_subset (in_core ha) (hu _ ha) hx

end

end Mettapedia.Combinatorics.WitnessRigidity.PairGround
