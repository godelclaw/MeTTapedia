import Mettapedia.Combinatorics.WitnessRigidity.PairGroundComplete

/-!
# The only possible alternative at the optimum is the previous integer
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PairGround
open Finset PersistentProbe
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}

variable {x y z : I} {M D N u : ℕ} {G H : Finset (Finset I)} {C : Finset I → Finset I}
variable {e : ℕ}

def Optimum (t D m : ℕ) : Prop :=
  m = pivot t D ∨ (m+1 = pivot t D ∧ (t+1)*(m+1) = t*(D+1))

theorem increment (ht : 0 < t) (hm : m < D) :
    t*gain t D (m+1) + (t+1)*(m+1)*m.choose (t-1) =
    t*gain t D m + t*(D+1)*m.choose (t-1) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hm
  have hu := Nat.add_one_mul_choose_eq m k
  rw [Nat.choose_succ_succ'] at hu
  rw [gain,gain,Nat.choose_succ_succ',Nat.succ_sub_one,
    show m.succ+r-(m+1) = r by omega,show m.succ+r-m = r+1 by omega]
  linarith

theorem Optimum.peak_eq (h : Optimum t D m) (ht : 0 < t) :
    gain t D m = peak t D := by
  rcases h with rfl|⟨he,h⟩
  · rfl
  have hm := he.le.trans (pivot_le t D)
  have he' := increment ht hm
  rw [h] at he'
  rw [peak,← he]
  exact (Nat.eq_of_mul_eq_mul_left ht (Nat.add_right_cancel he')).symm

theorem close_to_peak (ht : 2 ≤ t) (hm : t ≤ m) (hp : m ≤ pivot t D)
    (he : t*(peak t D - gain t D m) < m) : Optimum t D m := by
  rcases hp.eq_or_lt with h|h
  · exact Or.inl h
  have hd := h.trans_le (pivot_le t D)
  have hv := pivot_iff.mp h
  rcases hv.eq_or_lt with hh|hh
  · exact Or.inr ⟨le_antisymm h (by
      exact Nat.le_of_mul_le_mul_left ((pivot_iff.mp (le_refl (pivot t D))).trans
        hh.ge) (Nat.succ_pos t)),hh⟩
  have ha := Nat.mul_le_mul_right (m.choose (t-1)) hh
  rw [add_mul,one_mul] at ha
  have hb := increment (by omega : 0 < t) hd
  have hc := binom_linear (by omega : 0 < t-1) (show t-1 < m by omega)
  have hu := Nat.add_sub_of_le (gain_le t D m)
  linarith only [he,ha,hb,hc,congrArg (t * ·) hu,
    Nat.mul_le_mul_left t (gain_le t D (m+1))]

theorem Window.core_bounds (h : Window G C t D e) (hs : Stable t b D e) :
    b ≤ (core G).card ∧ (core G).card ≤ pivot t D := by
  obtain ⟨R,hr⟩ := h.dominant hs.toLarge
  refine ⟨?_,(card_le_card (h.inside hs hr)).trans (h.ceiling hs hr)⟩
  have := h.slack
  have := hs.pivot_low
  have := hs.spare
  have := Nat.le_mul_of_pos_left (1+t*cost t+e) hs.positive
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.PairGround
