import Mettapedia.Combinatorics.WitnessRigidity.PairGroundMaximum

/-!
# Rewarding each pair by an arbitrary integer number of sites
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PairGround
open Finset PersistentProbe
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}

variable {x y z : I} {M D N u : ℕ} {G H : Finset (Finset I)} {C : Finset I → Finset I}
variable {e : ℕ}

theorem Rows.raise (h : Rows G C t D) (k : ℕ) : Rows G C t (D+k) :=
  ⟨h.toPairs,h.size,fun _ ha => (h.budget _ ha).trans (Nat.le_add_right ..)⟩

theorem Rows.pay (h : Rows G C t D) (k : ℕ) :
    total G C t (D+k) = total G C t D + G.card*k := by
  have he (A) (ha : A ∈ G) : paid t (D+k) (C A) = paid t D (C A) + k := by
    have := h.budget _ ha
    unfold paid
    omega
  rw [total,sum_congr rfl he,sum_add_distrib,sum_const,smul_eq_mul,total]

theorem Rows.reward_bound (h : Rows G C t D) (k : ℕ) (ht : 2 ≤ t)
    (hd : cutoff t ≤ D+k) :
    (span G C).card + G.card*k ≤ peak t (D+k) + pivot t (D+k) := by
  obtain ⟨b,hs⟩ := stable_exists ht (e := 0) (by simpa using hd)
  let F := PairGround.internal G C
  have hr : Rows G F t (D+k) := h.internal.raise k
  have hu : (span G C).card + G.card*k ≤ (core G).card + total G F t (D+k) := by
    unfold F
    rw [h.internal.pay,← add_assoc]
    exact Nat.add_le_add_right h.ambient _
  by_contra! hh
  have := hr.balance
  have hw : Window G F t (D+k) 0 := ⟨⟨hr,by omega⟩,by omega⟩
  have := (hw.core_bounds hs).2
  omega

theorem crossing_reward (hk : D ≤ pivot t (D+k)) :
    ∃ j ≤ k, pivot t (D+j) = D := by
  have hx : ∃ r, D ≤ pivot t (D+r) := ⟨k,hk⟩
  let j := Nat.find hx
  have he : D ≤ pivot t (D+j) := Nat.find_spec hx
  refine ⟨j,Nat.find_min' hx hk,le_antisymm ?_ he⟩
  by_contra! hh
  have hj : 0 < j := by
    by_contra! hz
    have := pivot_le t (D+j)
    omega
  have hn : D ≤ pivot t (D+(j-1)) := by
    rw [pivot_iff]
    have := pivot_iff.mp hh
    rw [show D+(j-1)+1=D+j by omega]
    nlinarith
  have : j ≤ j-1 := Nat.find_min' hx hn
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.PairGround
