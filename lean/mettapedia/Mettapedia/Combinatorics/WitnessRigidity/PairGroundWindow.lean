import Mettapedia.Combinatorics.WitnessRigidity.PairGroundMargin

/-!
# No exceptional rows can occur within the linear window
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PairGround
open Finset PersistentProbe
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}

variable {x y z : I} {M D N u : ℕ} {G H : Finset (Finset I)} {C : Finset I → Finset I}
variable {e : ℕ}

structure Window (G : Finset (Finset I)) (C : Finset I → Finset I) (t D e : ℕ) : Prop
    extends Near G C t D where
  slack : loss G C t D + pivot t D ≤ (core G).card + e

theorem Window.ceiling (h : Window G C t D e) (hs : Stable t b D e)
    (hr : Dense G C t b D R) : R.card ≤ pivot t D := by
  by_contra! hh
  let q := R.card-pivot t D
  have hp : 0 < q := Nat.sub_pos_of_lt hh
  have hu := h.core_bound hs.toLarge hr hs.gap
  have hl : loss G C t D ≤ (1+t*cost t+e)*q := by
    have := h.slack
    have he : loss G C t D ≤ q+(t*cost t+e) := by unfold q; omega
    rw [add_assoc 1,add_mul,one_mul]
    exact he.trans (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hp) _)
  have hc : b*q ≤ t*loss G C t D := by
    have hz := Nat.add_sub_of_le (gain_le t D R.card)
    have he := hs.slope hh.le hr.high
    change t * gain t D R.card + 2*b*q ≤ t * peak t D at he
    linarith only [he, Nat.mul_le_mul_left t (hr.below h.toRows hs.toLarge hs.dense),
      congrArg (t * ·) hz]
  have hw := Nat.mul_lt_mul_of_pos_right hs.spare hp
  rw [mul_assoc t] at hw
  exact hw.not_ge (hc.trans (Nat.mul_le_mul_left _ hl))

theorem Window.first_loss (h : Window G C t D e) (hs : Stable t b D e) :
    PairGround.loss G C t D ≤ t*cost t+e := by
  obtain ⟨R,hr⟩ := h.dominant hs.toLarge
  have := h.core_bound hs.toLarge hr hs.gap
  have := h.ceiling hs hr
  have := h.slack
  omega

theorem Window.clean (h : Window G C t D e) (hs : Stable t b D e) :
    bad G C b = ∅ := by
  by_contra hn
  have hh := Nat.le_mul_of_pos_left b (card_pos.mpr (nonempty_iff_ne_empty.mpr hn))
  have hl := h.bad_le hs.positive hs.le hs.small
  have he := hs.limit (k := 1+charge t) (by unfold strength; omega)
  exact he.not_ge (hh.trans (hl.trans (Nat.mul_le_mul_left _ (by have := h.first_loss hs; omega))))

theorem Window.inside (h : Window G C t D e) (hs : Stable t b D e)
    (hr : Dense G C t b D R) : core G ⊆ R := by
  intro i hi
  obtain ⟨A,ha,hx⟩ := mem_core.mp hi
  by_contra hn
  have hh := h.outside_bad hs.toLarge hr hs.gap ha (fun h => hn (h hx))
  rw [h.clean hs] at hh
  exact notMem_empty _ hh

theorem Window.small_loss (h : Window G C t D e) (hs : Stable t b D e) :
    PairGround.loss G C t D ≤ e := by
  obtain ⟨R,hr⟩ := h.dominant hs.toLarge
  have := (card_le_card (h.inside hs hr)).trans (h.ceiling hs hr)
  have := h.slack
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.PairGround
