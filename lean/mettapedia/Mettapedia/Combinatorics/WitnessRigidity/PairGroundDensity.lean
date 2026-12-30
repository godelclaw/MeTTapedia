import Mettapedia.Combinatorics.WitnessRigidity.PairGroundAverage

/-!
# Many rows have complete substitution links
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PairGround
open Finset PersistentProbe
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}

variable {x y z : I} {M D N u : ℕ} {G H : Finset (Finset I)} {C : Finset I → Finset I}

structure Large (t b D : ℕ) : Prop extends Scale t b D where
  two : 2 ≤ t
  cutoff : 6*norm t*cost t ≤ b

structure Near (G : Finset (Finset I)) (C : Finset I → Finset I) (t D : ℕ) : Prop
    extends Rows G C t D where
  close : loss G C t D ≤ (core G).card

theorem Scale.bp (h : Scale t b D) : 0 < b := (Nat.succ_pos t).trans_le h.start

theorem Scale.bd (h : Scale t b D) : b ≤ D := by
  have hn := norm_pos t
  exact (Nat.le_mul_of_pos_left b (by positivity : 0 < 8 * norm t)).trans h.low

theorem Scale.dp (h : Scale t b D) : 0 < D := h.bp.trans_le h.bd

theorem Near.loss_le (h : Near G C t D) (hs : Scale t b D) :
    loss G C t D ≤ cost t * b := by
  apply h.close.trans
  apply (h.linear hs h.close).1.trans
  unfold cost
  gcongr
  omega

theorem Near.few (h : Near G C t D) (hs : Scale t b D) :
    (costly G C 1).card ≤ cost t * b := by
  have hl := costly_le G C 1
  rw [mul_one] at hl
  refine hl.trans ((h.misses_le hs.le).trans ?_)
  have hu := h.close.trans (h.linear hs h.close).1
  apply (Nat.mul_le_mul_left _ hu).trans
  unfold cost
  nlinarith [Nat.zero_le (width t * b)]

theorem Near.count (h : Near G C t D) (hs : Scale t b D) :
    D^t ≤ norm t * (G.card + cost t) := by
  have he : total G C t D ≤ G.card*D := by
    unfold total
    rw [← smul_eq_mul,← sum_const]
    exact sum_le_sum fun _ _ => Nat.sub_le ..
  have hh := (h.loss_le hs).trans (Nat.mul_le_mul_left _ hs.bd)
  have hc : peak t D ≤ (G.card + cost t)*D := by
    rw [add_mul,← h.balance]
    omega
  apply Nat.le_of_mul_le_mul_right _ hs.dp
  rw [← pow_succ,mul_assoc]
  exact (peak_lower hs.le).trans (Nat.mul_le_mul_left _ hc)

theorem sound_cover (G : Finset (Finset I)) (C : Finset I → Finset I) (b : ℕ) :
    G ⊆ sound G C b ∪ bad G C b ∪ costly G C 1 := by
  intro A ha
  by_cases hn : defect G C A = 0
  · rcases lt_or_ge (C A).card (2*b) with h|h
    · exact mem_union_left _ (mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨ha,h⟩)))
    exact mem_union_left _ (mem_union_left _ (mem_sound.mpr ⟨ha,hn,h⟩))
  exact mem_union_right _ (mem_filter.mpr ⟨ha,Nat.one_le_iff_ne_zero.mpr hn⟩)

theorem Near.density (h : Near G C t D) (hs : Large t b D) :
    D^t ≤ 2*norm t*(sound G C b).card := by
  have hh := (card_le_card (sound_cover G C b)).trans
    ((card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) (h.few hs.toScale)))
  have hb := (h.linear hs.toScale h.close).2
  have hc : cost t ≤ cost t*b := Nat.le_mul_of_pos_right _ hs.bp
  have hu : G.card + cost t ≤ (sound G C b).card + 3*cost t*b := by linarith
  have he := (h.count hs.toScale).trans (Nat.mul_le_mul_left _ hu)
  have hw : b^2 ≤ D^t := (Nat.pow_le_pow_left hs.bd 2).trans
    (Nat.pow_le_pow_right hs.dp hs.two)
  have hy := Nat.mul_le_mul_right b hs.cutoff
  linarith

end

end Mettapedia.Combinatorics.WitnessRigidity.PairGround
