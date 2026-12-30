import Mettapedia.Combinatorics.WitnessRigidity.TwoFamiliesConvex

/-!
# Supporting lines and total incidence cost
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
open Finset Module
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}

variable {x y z : I} {M D N u : ℕ} {G H : Finset (Finset I)} {C : Finset I → Finset I}
variable {F : I → ℝ} {w : Fin (b+1) → J → ℝ} {f g : J → ℝ}

namespace Circle

variable {s : ℕ}


def tilt (m k s : ℕ) := price m s + (s : ℝ) * slope m k

theorem tilt_step (m k s : ℕ) :
    tilt m k (s+1) - tilt m k s = slope m k - slope m s := by
  unfold tilt slope
  push_cast
  ring

theorem supporting (hk : 0 < k) (hm : k+1 ≤ m/2) (hs : 0 < s) (h : s ≤ m/2) :
    tilt m k k ≤ tilt m k s := by
  rcases le_total k s with hh|hh
  · induction s, hh using Nat.le_induction with
    | base => exact le_rfl
    | succ t ht ih =>
      have he := slope_anti hk ht h
      exact (ih (by omega) (by omega)).trans (sub_nonneg.mp
        ((sub_nonneg.mpr he).trans_eq (tilt_step m k t).symm))
  suffices haux : ∀ t, s ≤ t → t ≤ k → tilt m k t ≤ tilt m k s from haux _ hh le_rfl
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact fun _ => le_rfl
  | succ t ht ih =>
    intro he
    have hh := slope_anti (hs.trans_le ht) (by omega : t ≤ k) hm
    exact (sub_nonpos.mp ((tilt_step m k t).le.trans (sub_nonpos.mpr hh))).trans
      (ih (by omega))

variable [Fintype I] [Fintype J] {Z : I → Finset J}

theorem Short.linear (hh : Short Z) (hk : 0 < k) (hm : k+1 ≤ Fintype.card J/2)
    (hu : ∑ i, (Z i).card ≤ u) :
    Fintype.card I * tilt (Fintype.card J) k k ≤
      1 + (u : ℝ) * slope (Fintype.card J) k := by
  let _ : NeZero (Fintype.card J) := ⟨by omega⟩
  have he := sum_le_sum (s := univ) fun i _ =>
    supporting hk hm (hh.pos i) (by have := hh.half i; omega)
  rw [sum_const,card_univ,nsmul_eq_mul] at he
  apply he.trans
  conv_lhs =>
    unfold tilt
    rw [sum_add_distrib,← sum_mul]
  exact add_le_add hh.bollobas
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hu) (slope_nonneg hm))

end Circle

end

end Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
