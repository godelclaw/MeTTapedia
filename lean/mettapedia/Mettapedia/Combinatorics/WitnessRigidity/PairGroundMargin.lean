import Mettapedia.Combinatorics.WitnessRigidity.PairGroundToll

/-!
# An explicit linear window around the maximum ground-set size
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PairGround
open Finset PersistentProbe
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}

variable {x y z : I} {M D N u : ℕ} {G H : Finset (Finset I)} {C : Finset I → Finset I}
variable {e : ℕ}

def expense (t : ℕ) := 2*norm t*factor t*charge t
def strength (t : ℕ) := t + (1+charge t) + expense t
def reserve (t : ℕ) :=
  t+1 + 2*(1+charge t)*t + 6*norm t*cost t + (2*error t+2) +
    2*error t*t.factorial + (strength t * (1+t*cost t) + 1)
def cutoff (t : ℕ) := reserve t * (8*norm t)

structure Stable (t b D e : ℕ) : Prop extends Large t b D where
  gap : 2*error t+1 < b
  dense : 2*error t*t.factorial ≤ b
  margin : strength t * (1+t*cost t+e) < b

theorem stable_exists (ht : 2 ≤ t) (hd : (e+1)*cutoff t ≤ D) :
    ∃ b, Stable t b D e := by
  let c := 8*norm t
  have hc : 0 < c := Nat.mul_pos (by decide) (norm_pos _)
  let b := D/c
  have hb : (e+1)*reserve t ≤ b := (Nat.le_div_iff_mul_le hc).mpr (by
    rw [mul_assoc]; exact hd)
  have he : reserve t ≤ b := (Nat.le_mul_of_pos_left _ (Nat.succ_pos e)).trans hb
  have hf : t+1 ≤ b := by unfold reserve at he; omega
  have hu : D < (b+1)*c := by
    by_contra! h
    exact Nat.not_succ_le_self b ((Nat.le_div_iff_mul_le hc).mpr h)
  have hh : D ≤ unit t*b := by
    refine hu.le.trans ((Nat.mul_le_mul_right _ (show b+1 ≤ 2*b by omega)).trans ?_)
    unfold c unit
    exact le_of_eq (by ring)
  have hm : strength t * (1+t*cost t+e) < b := by
    have hl : strength t * (1+t*cost t) < reserve t := by unfold reserve; omega
    have hv : strength t ≤ reserve t :=
      (Nat.le_mul_of_pos_right _ (by omega : 0 < 1+t*cost t)).trans hl.le
    rw [add_mul,one_mul] at hb
    rw [mul_add,mul_comm (strength t) e]
    have := Nat.mul_le_mul_left e hv
    omega
  unfold reserve at he
  exact ⟨b,⟨⟨⟨by omega,hf,Nat.mul_div_le D c,hh,by omega⟩,ht,by omega⟩,
    by omega,by omega,hm⟩⟩

theorem Stable.limit (h : Stable t b D e) (hk : k ≤ strength t) :
    k * (1+t*cost t+e) < b :=
  lt_of_le_of_lt (Nat.mul_le_mul_right _ hk) h.margin

theorem Stable.spare (h : Stable t b D e) : t*(1+t*cost t+e) < b :=
  h.limit (by unfold strength; omega)

theorem Stable.room (h : Stable t b D e) : e ≤ pivot t D := by
  have := h.spare
  have := Nat.le_mul_of_pos_left (1+t*cost t+e) h.positive
  have := h.pivot_low
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.PairGround
