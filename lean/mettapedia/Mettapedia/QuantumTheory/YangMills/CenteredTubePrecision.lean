import Mettapedia.QuantumTheory.YangMills.CenteredTubeHistory
import Mettapedia.QuantumTheory.YangMills.CenteredCellPrecision

/-!
# Cubic growth of the comparison in the centered cell trees

Use a different weight in the triangle inequality at each depth.
The slack of order width squared pays for the newly added step.
Only the geometric proliferation of copies on the faces remains.
-/

set_option autoImplicit false
noncomputable section

open Finset
open scoped Classical Quaternion

namespace Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.CellGauge

open CenteredConnectors CenteredWords CenteredTileBound
open CenteredTileBound.Exchange (linkNoise linkNoise_nn)
open SU2WilsonBlockPilot (SU2)

variable {n : Axis → ℕ} [∀ i, NeZero (n i)] {k m : ℕ}

namespace Tube

theorem weighted_triangle (U W R : Field (Box n) SU2) {s : ℝ} (hs : 0 ≤ s) :
    s * mass U R ≤ (1+s)*s * mass U W + (1+s) * mass W R := by
  unfold mass
  simp only [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun x _ => sum_le_sum fun i _ => ?_
  have h := pow_le_pow_left₀ (show 0 ≤ gap (U (x,i)) (R (x,i)) from norm_nonneg _)
    (triangle (U (x,i)) (W (x,i)) (R (x,i))) 2
  nlinarith only [mul_le_mul_of_nonneg_left h hs,
    sq_nonneg (s * gap (U (x,i)) (W (x,i)) - gap (W (x,i)) (R (x,i)))]

private theorem increment {a w P u x y D : ℝ} (ha : 3 ≤ a) (hw : w = 1 ∨ 2 ≤ w)
    (hp : 0 ≤ P) (hu : u ≤ a^3 * P) (hx : x ≤ (3*w^3-3*w^2)*P)
    (hd : D ≤ 4*w^3*P) (ht : ∀ s : ℝ, 0 ≤ s →
      s * y ≤ (1+s)*s * u + (1+s) * (a^3 * x)) :
    y ≤ (3*(w*a)^3-3*(w*a)^2)*P ∧ y+D ≤ 4*(w*a)^3*P := by
  have hw1 : 1 ≤ w := by rcases hw with rfl|hw <;> linarith
  have ha0 : 0 < a := by linarith
  have hw0 : 0 < w := by linarith
  let s := 3*w-2
  have hs : 0 < s := by unfold s; linarith
  have hb : 0 ≤ (w-1)*(3*w-1)*(w-2) := by
    rcases hw with rfl|hw
    · norm_num
    · exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have hy : y ≤ (3*(w*a)^3-3*(w*a)^2)*P := by
    apply le_of_mul_le_mul_left _ hs
    refine (ht s hs.le).trans ((add_le_add (mul_le_mul_of_nonneg_left hu (by positivity))
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx (by positivity))
        (by positivity))).trans ?_)
    apply sub_nonneg.mp
    have hc : 0 ≤ (a-3)*a^2*w^2*s := by
      have := sub_nonneg.mpr ha
      positivity
    convert mul_nonneg (add_nonneg (mul_nonneg (pow_nonneg ha0.le 3) hb) hc) hp using 1
    unfold s
    ring
  refine ⟨hy,(add_le_add hy hd).trans ?_⟩
  rw [← add_mul]
  have ha3 : 4 ≤ a ^ 3 := by
    exact le_trans (by norm_num : (4:ℝ) ≤ 3^3) (pow_le_pow_left₀ (by norm_num) ha 3)
  apply mul_le_mul_of_nonneg_right _ hp
  rw [mul_pow w a 3]
  nlinarith only [mul_le_mul_of_nonneg_right ha3 (pow_nonneg hw0.le 3),sq_nonneg (w*a)]

def price (k : ℕ) := 4 * localPrice k * (1 + cap k)

theorem price_pos (k : ℕ) : 0 < price k := by
  have := cap_pos k
  unfold price localPrice cellPrice
  positivity

variable {S : Mask n} {V R : Field (Box n) SU2} {N D : ℝ}

def Frame.payment (C : Frame S) (k : ℕ) (V : Field (Box n) SU2) (N : ℝ) :=
  localPrice k * (C.allowance k V N + N)

theorem Frame.payment_nn (C : Frame S) (k : ℕ) (V : Field (Box n) SU2)
    (hN : 0 ≤ N) : 0 ≤ C.payment k V N :=
  mul_nonneg (localPrice_nn k)
    (add_nonneg ((energy_nn S V).trans (C.enough V k hN)) hN)

private theorem comparison (hk : 1 ≤ k) (h : Bundle k m V R S N D) :
    ∃ C : Frame S,
      mass V R ≤ (3*((2*(k:ℝ)+1)^m)^3-3*((2*(k:ℝ)+1)^m)^2)*C.payment k V N ∧
      D ≤ 4*((2*(k:ℝ)+1)^m)^3*C.payment k V N := by
  rename_i hsize
  revert hsize
  induction h with
  | @stop n V =>
    intro hsize
    refine ⟨Frame.terminal n,?_⟩
    have := (Frame.terminal n).payment_nn k V (N := 0) le_rfl
    simp [mass,gap]
    positivity
  | @step n hn m U V R S N D r hr h ih =>
    intro hsize
    obtain ⟨C,hx,hd⟩ := @ih hn
    refine ⟨C.lift k,?_⟩
    let a := 2*(k:ℝ)+1
    have ha : 3 ≤ a := by
      have hh : (1:ℝ) ≤ k := by exact_mod_cast hk
      unfold a
      linarith
    have hw : a^m = 1 ∨ 2 ≤ a^m := by
      cases m with
      | zero => exact Or.inl (pow_zero a)
      | succ m =>
        right
        rw [pow_succ]
        exact le_trans (by linarith : 2 ≤ a) (le_mul_of_one_le_left
          (by linarith) (one_le_pow₀ (by linarith)))
    have hw1 : 1 ≤ a^m := one_le_pow₀ (by linarith)
    have hN := h.nonneg.1
    have hf := linkNoise_nn univ V U
    have hn' := add_nonneg hf hN
    have hc : C.payment k V N ≤ (C.lift k).payment k U (linkNoise U V univ + N) :=
      mul_le_mul_of_nonneg_left (add_le_add (C.advance V hk U N)
        (le_add_of_nonneg_left hf)) (localPrice_nn k)
    rw [pow_succ]
    apply increment (u := mass U (copy k V)) (x := mass V R)
      ha hw ((C.lift k).payment_nn k U hn')
    · refine (hr.budget S V).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add
        ((C.lift k).enough U k hn') (le_add_of_nonneg_right hN)) (localPrice_nn k))
          (by positivity)
    · apply hx.trans
      apply mul_le_mul_of_nonneg_left hc
      change 0 ≤ 3*(a^m)^3-3*(a^m)^2
      rw [show 3*(a^m)^3-3*(a^m)^2 = 3*(a^m)^2*(a^m-1) by ring]
      exact mul_nonneg (by positivity) (sub_nonneg.mpr hw1)
    · exact hd.trans (mul_le_mul_of_nonneg_left hc (by positivity))
    · intro s hs
      have ht := weighted_triangle U (copy k V) (copy k R) hs
      rw [scale_mass] at ht
      exact ht

end Tube

/-- All internal levels together cost at most a constant times the
number of copies of one terminal link. The curvature on every
terminal double seam has already been removed. -/
theorem Bundle.sharp {S : Mask n} {V R : Field (Box n) SU2} {N D : ℝ}
    (h : Bundle k m V R S N D) (hk : 1 ≤ k) :
    D ≤ Tube.price k * ((2*(k:ℝ)+1)^m)^3 * (energy S V + N) := by
  obtain ⟨C,_,hd⟩ := Tube.comparison hk h
  have hn := h.nonneg.1
  refine hd.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add (C.bounded V k hn) (le_add_of_nonneg_left (energy_nn S V) (a := N)))
      (localPrice_nn k)) (by positivity)).trans ?_)
  rw [Tube.price]
  exact le_of_eq (by ring)

end Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.CellGauge
