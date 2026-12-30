import Mettapedia.Combinatorics.WitnessRigidity.PairGroundSlope

/-!
# A common second-entry size gives a common loss of capacity
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PairGround
open Finset PersistentProbe
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}

variable {x y z : I} {M D N u : ℕ} {G H : Finset (Finset I)} {C : Finset I → Finset I}

theorem Rows.toll (h : Rows G C t D) (hs : H ⊆ G)
    (hm : ∀ A ∈ H, t + (C A).card = m) :
    H.card * (peak t D - gain t D m) ≤ m.choose t * loss G C t D := by
  let v := peak t D - gain t D m
  let f := fun A => if A ∈ H then v else 0
  let k := m.choose t
  have he (A) (ha : A ∈ G) :
      ((id A).card + (C A).card).choose (id A).card *
      (k * paid t D (C A) + f A) ≤ k * peak t D := by
    rw [id,h.size _ ha]
    by_cases hh : A ∈ H
    · simp only [f,ite_eq_left hh,paid,hm A hh]
      change k * (gain t D m + (peak t D - gain t D m)) ≤ _
      rw [Nat.add_sub_of_le (gain_le ..)]
    simp only [f,ite_eq_right hh,add_zero]
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left k (gain_le ..)
  have hc := h.capacity _ he
  have hf : ∑ A ∈ G, f A = H.card*v := by
    rw [← sum_subset hs (fun _ _ hn => by simp [f,hn]),
      sum_congr rfl (fun A ha => show f A = v by simp [f,ha])]
    simp
  rw [sum_add_distrib,hf,← mul_sum] at hc
  change k * total G C t D + H.card*v ≤ k * peak t D at hc
  change H.card*v ≤ k * loss G C t D
  rw [← h.balance,mul_add] at hc
  omega

theorem Dense.majority (hr : Dense G C t b D R) (h : Rows G C t D)
    (hs : Large t b D) (hb : 2*error t*t.factorial ≤ b) :
    R.card.choose t ≤ 2*(cluster G C R).card := by
  have hw := card_sdiff_add_card_eq_card (h.cluster_sub R)
  rw [card_powersetCard] at hw
  change (absent G C t R).card + _ = _ at hw
  have hp : b^2 ≤ t.factorial * R.card.choose t := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    have hn : b ≤ R.card+1-t := by have := hr.low; omega
    exact (Nat.pow_le_pow_right hs.bp hs.two).trans ((Nat.pow_le_pow_left hn _).trans
      (Nat.pow_sub_le_descFactorial R.card t))
  have hl : 2 * error t * b ≤ R.card.choose t := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos t)
    exact le_trans (by linarith [Nat.mul_le_mul_right b hb]) hp
  rw [mul_assoc] at hl
  have := hr.gaps
  omega

theorem Dense.below (hr : Dense G C t b D R) (h : Rows G C t D)
    (hs : Large t b D) (hb : 2*error t*t.factorial ≤ b) :
    peak t D - gain t D R.card ≤ 2*loss G C t D := by
  have hn := hr.majority h hs hb
  have hh : ∀ A ∈ cluster G C R, t + (C A).card = R.card := by
    intro A ha
    obtain ⟨hg,_,he⟩ := mem_cluster.mp ha
    exact (h.region_size hg).symm.trans (congrArg card he)
  have he := h.toll (filter_subset _ _) hh
  have hp : 0 < R.card.choose t := Nat.choose_pos (by have := hr.low; omega)
  apply Nat.le_of_mul_le_mul_left _ hp
  refine (Nat.mul_le_mul_right _ hn).trans ?_
  rw [mul_assoc,mul_left_comm (R.card.choose t)]
  exact Nat.mul_le_mul_left 2 he

end

end Mettapedia.Combinatorics.WitnessRigidity.PairGround
