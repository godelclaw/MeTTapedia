import Mettapedia.Combinatorics.WitnessRigidity.PairGroundExclude

/-!
# Positive probability for a prescribed local order with exclusions
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PairGround
open Finset PersistentProbe
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}

variable {x y z : I} {M D N u : ℕ} {G H : Finset (Finset I)} {C : Finset I → Finset I}
variable {F F₀ : ((I → ℕ) → ℝ) → ℝ} {f g : (I → ℕ) → ℝ}
variable {K : I → ((I → ℕ) → ℝ) → ℝ} {q w : I → ℕ}

def stops (t : ℕ) := 2 * (1 + 2^(t+1)) * (2*t+2).factorial

theorem stops_pos (t : ℕ) : 0 < stops t := by unfold stops; positivity

theorem wrong_bound (h : Sample S (k*D) F) (hr : Rows G C t D)
    (hs : core G ⊆ S) (ht : T ⊆ S) (hc : T.card = t+1)
    (hx : X ⊆ S) (hd : X.card ≤ D) (hh : Disjoint T X) :
    2 * k * F (wrong S.card T X G) ≤ stops t * oneOrder (t+1) (k*D) := by
  have h₁ := single_bound h ht hc hx hd hh
  have h₂ := sum_le_sum (s := T.powerset) (fun B _ => slice_bound h hr hs ht hc B)
  rw [← mul_sum,sum_const,nsmul_eq_mul,card_powerset,hc] at h₂
  unfold wrong
  rw [h.plus,h.sum T.powerset (fun B => risk S.card T (slice G T B)),stops]
  push_cast at *
  linarith

theorem controlled (h : Sample S (stops t*D) F) (hr : Rows G C t D)
    (hs : core G ⊆ S) (ht : T ⊆ S) (hc : T.card = t+1)
    (hx : X ⊆ S) (hd : X.card ≤ D) (hh : Disjoint T X) (q : I → ℕ) :
    oneOrder (t+1) (stops t*D) ≤ 2 * F (isolate S.card T X G q) := by
  have hw := wrong_bound h hr hs ht hc hx hd hh
  rw [mul_comm (2:ℝ),mul_assoc] at hw
  have hn := le_of_mul_le_mul_left hw (Nat.cast_pos.mpr (stops_pos t))
  have hl := (h.sorted T ht q).trans (h.mono _ _ (clear_charge S.card T X G q))
  rw [h.plus,hc] at hl
  linarith

end

end Mettapedia.Combinatorics.WitnessRigidity.PairGround
