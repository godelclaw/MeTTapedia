import Mettapedia.Combinatorics.WitnessRigidity.OrbitSecond

/-!
# An unconditional exponent for the image of a regular quadratic

For the smallest image exponent β among subgroups, the mass estimate
gives 2 ≤ 4β − β². Therefore β ≥ 2 − √2. Induction on the subgroup
order avoids choosing logarithms of ratios on the trivial subgroup.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Orbit
open Finset
variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq X] [DecidableEq Y]

open Real

variable {S : Finset X} {f : X → Y} {H : X → X → Y} {β : ℝ}

omit [DecidableEq X] in
theorem Regular.log_mass (h : Regular f H) (s : GroupSet S) (p : Growth f S β)
    (lo : 1 ≤ 2*β) (hi : β ≤ 1) :
    log (mass H S) ≤ 2 * log #(S.image f) + β * (1-β) * log #S :=
  eliminate (by exact_mod_cast h.mass_pos s) lo hi (h.upper s) (h.first s p)
    (h.second s p (by linarith))

omit [DecidableEq X] in
theorem Regular.log_energy (h : Regular f H) (s : GroupSet S) :
    2 * log #S ≤ log #(S.image f) + log (mass H S) := by
  have t := s.pos
  have n := s.values f
  have k := h.mass_pos s
  have e := log_le_log (show (0:ℝ) < (#S:ℝ)^2 by positivity)
    (show _ ≤ (#(S.image f) : ℝ) * mass H S by exact_mod_cast h.energy s)
  rw [log_mul (by positivity) (by positivity),log_pow] at e
  simpa only [Nat.cast_ofNat] using e

theorem solve {D N R : ℝ} (pos : 0 < D) (eq : N = β*D)
    (a : R ≤ 2*N + β*(1-β)*D) (b : 2*D ≤ N + R) : 2 - √2 ≤ β := by
  have t : 2 ≤ 4*β - β^2 := by
    apply le_of_mul_le_mul_right _ pos
    rw [eq] at a b
    linear_combination a + b
  by_contra! h
  have q := mul_self_lt_mul_self (sqrt_nonneg (2:ℝ)) (by linarith : √2 < 2-β)
  rw [← pow_two,sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] at q
  nlinarith

omit [DecidableEq X] in
theorem Regular.bound (h : Regular f H) (s : GroupSet S) :
    (2 - √2) * log #S ≤ log #(S.image f) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have t := s.pos
    have n := s.values f
    have j := card_image_le (s := S) (f := f)
    have i : (0:ℝ) < #S := by exact_mod_cast t
    have k : (0:ℝ) < #(S.image f) := by exact_mod_cast n
    by_cases small : #S ≤ 1
    · have l : #S = 1 := by omega
      have m : #(S.image f) = 1 := by omega
      simp [l,m]
    have a := log_pos (show (1:ℝ) < #S by exact_mod_cast lt_of_not_ge small)
    let β := log #(S.image f) / log #S
    have eq : log #(S.image f) = β * log #S := (div_mul_cancel₀ _ a.ne').symm
    have hi : β ≤ 1 := (div_le_one a).mpr (log_le_log k (by exact_mod_cast j))
    have lo : 1 ≤ 2*β := by
      have v := log_le_log i
        (show (#S:ℝ) ≤ (#(S.image f) : ℝ)^2 by exact_mod_cast h.odd_bound s)
      rw [log_pow,eq] at v
      norm_num at v
      apply le_of_mul_le_mul_right _ a
      linarith
    by_contra! less
    have lt : β < 2 - √2 := (div_lt_iff₀ a).mpr less
    have growth : Growth f S β := by
      intro U sub g
      rcases eq_or_ssubset_of_subset sub with rfl|u
      · exact eq.ge
      have nonneg := log_nonneg (show (1:ℝ) ≤ #U by exact_mod_cast g.pos)
      exact (mul_le_mul_of_nonneg_right lt.le nonneg).trans (ih U u g)
    exact lt.not_ge (solve a eq (h.log_mass s growth lo hi) (h.log_energy s))

end Mettapedia.Combinatorics.WitnessRigidity.Orbit
