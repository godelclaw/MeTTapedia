import Mettapedia.QuantumTheory.YangMills.RepairRadialHistory

/-!
# Geometric power decay and moving thresholds on repaired histories

The power rate is the area multiplier on a constant two-form
raised to p − 2. At a moving threshold t the input cost is quadratic
near zero, and every chord above t pays at least half of t times
its length before multiplication by the common dissipation rate.
-/

set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace Mettapedia.QuantumTheory.YangMills.PuncturedGauge.RadialCover

open CenteredConnectors CenteredWords SU2CenteredBlock CenteredTileBound
open CenteredTileBound.Exchange
open SU2WilsonBlockPilot (SU2)
open Mettapedia.Combinatorics.PolymerGas
open CoverBox (box crowded)
open CoverBox.Packing (Budget)
open Mettapedia.Analysis (RadialCost)
open CenteredTileBound.Excess (Layer)

open Mettapedia.Analysis.RadialCost

variable {k m : ℕ} (D : Scheme k) {X : ℕ → Layer} {N : ℕ → ℝ}

def width := min (1/2) (min (1/2) (allowance D) / Real.log (area k))

theorem width_pos : 0 < width D := by
  have := allowance_pos D
  have := Real.log_pos (show 1 < area k by linarith only [area_large D.odd])
  unfold width
  positivity

theorem exponent {p : ℝ} (hp : 2 - width D ≤ p) : 3/2 ≤ p := by
  have h : width D ≤ 1/2 := min_le_left _ _
  linarith only [hp,h]

theorem power_test {p : ℝ} (hp : 2 - width D ≤ p) (hp' : p ≤ 2) :
    let f := power p (by linarith only [exponent D hp]) hp'
    Admissible D f f (area k ^ (p-2)) := by
  have ha := area_large D.odd
  have hh := Real.log_pos (show 1 < area k by linarith)
  have he := (le_div_iff₀ hh).mp
    ((show 2-p ≤ width D by linarith only [hp]).trans (min_le_right _ _))
  have hl : 1 - min (1/2) (allowance D) ≤ area k ^ (p-2) := by
    rw [Real.rpow_def_of_pos (area_pos _)]
    linarith only [he, Real.add_one_le_exp (Real.log (area k) * (p-2))]
  refine ⟨power_comparison (exponent D hp) hp' (area_pos k),
    by linarith only [hl,min_le_left (1/2) (allowance D)],
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith),?_,?_⟩
  · intro x hx
    exact le_mul_of_one_le_left (Real.rpow_nonneg hx p) (by norm_num)
  · simp only [power,Real.one_rpow,mul_one]
    linarith only [hl,min_le_right (1/2) (allowance D)]

variable {D}

/-- Arbitrary terminal region, positive repair branches and noise.
The same multiplier discounts the whole time series of excess costs. -/
theorem power_history (hD : D.Prepared) {p : ℝ} (hp : 2 - width D ≤ p) (hp' : p ≤ 2)
    (h : ∀ i < m, Move D (power p (by linarith only [exponent D hp]) hp')
      (X i) (X (i+1)) (N i)) :
    let r := area k ^ (p-2)
    ratio D.q * Radial.faceSum (fun u => u^p) (X m).U (X m).sites +
        rate D * ∑ i ∈ range m, r^(m-1-i) *
          Radial.faceSum (fun u => u*u^p) (X i).U (X i).sites ≤
      r^m * Radial.faceSum (fun u => u^p) (X 0).U (X 0).sites +
        2 * Radial.majorant k * ∑ i ∈ range m, r^(m-1-i) * N i := by
  let f := power p (by linarith only [exponent D hp]) hp'
  have hf : 0 < f.val 1 := by simp [f,power]
  have ht := power_test D hp hp'
  exact history (F := fun _ => f) (C := fun _ u => u*u^p)
    hD (Real.rpow_nonneg (area_pos k).le _) (fun _ _ => hf) (fun _ _ => ht)
    (fun _ _ _ hu => le_add_of_nonneg_right (Radial.surplus_nn ht.compare hu)) h

variable {t s : ℝ}

theorem clipped_pos (ht : 0 < t) : 0 < (clipped t ht.le).val 1 := by
  refine lt_of_lt_of_le ?_ (huber_bounds (x := 1) ht.le).1
  positivity

theorem growing {b : ℝ} (hb : 0 ≤ b) (hst : s ≤ (1+b)*t) {x : ℝ} :
    huber s x ≤ (1+b)*huber t x := by
  rcases le_total x t with h|h
  · rw [huber_low h]
    exact (huber_le_sq _ _).trans (le_mul_of_one_le_left (sq_nonneg _) (by linarith))
  rw [huber_high h]
  have hi := mul_le_mul_of_nonneg_right hst (sub_nonneg.mpr h)
  rcases le_total x s with h'|h'
  · rw [huber_low h']
    linarith only [hi,mul_le_mul_of_nonneg_right h' (sub_nonneg.mpr h),
      mul_nonneg hb (sq_nonneg t),sq_nonneg (x-t)]
  rw [huber_high h']
  linarith only [hi,mul_nonneg hb (sq_nonneg t),sq_nonneg (s-t)]

def increase (D : Scheme k) := min 1 (allowance D)

theorem increase_pos (D : Scheme k) : 0 < increase D :=
  lt_min zero_lt_one (allowance_pos D)

theorem threshold (ht : 0 < t) (hst : s ≤ (1+increase D)*t) : s ≤ 2*t :=
  hst.trans (mul_le_mul_of_nonneg_right (by
    linarith only [show increase D ≤ 1 from min_le_left _ _]) ht.le)

theorem clip_test (ht : 0 < t) (hs : 0 < s) (hst : s ≤ (1+increase D)*t) :
    Admissible D (clipped s hs.le) (clipped t ht.le) 1 :=
  ⟨clipped_comparison ht.le hs.le (threshold ht hst) (area_large D.odd),by norm_num,le_rfl,
    fun {_} _ => Radial.clip_compare ht.le (threshold ht hst),
    growing (allowance_pos D).le (hst.trans (mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (min_le_right _ _)) ht.le))⟩

def due (t u : ℝ) := u*huber t u + if t ≤ u then t*u/2 else 0

theorem due_le (ht : 0 < t) (hs : 0 < s) (hst : s ≤ (1+increase D)*t)
    {u : ℝ} (hu : 0 ≤ u) :
    due t u ≤ charge (clipped s hs.le) (clipped t ht.le) k 1 u := by
  unfold due charge
  refine add_le_add le_rfl ?_
  split
  · next hx =>
    simp only [Radial.surplus,Radial.scaled,RadialCost.clipped,one_mul]
    have hi := huber_gain ht.le hs.le (threshold ht hst) (area_large D.odd) hx
    have hh := area_pos k
    have hl := (huber_bounds (x := u) ht.le).1
    rw [min_eq_right hx] at hl
    have hd : huber s (area k*u)/area k^2 ≤ huber t u/2 :=
      (div_le_iff₀ (by positivity)).mpr (by linarith only [hi])
    linarith only [hl,hd]
  exact Radial.surplus_nn (clip_test ht hs hst).compare hu

/-- Each noise uses the threshold of the output. The payment on the
input uses the threshold of the input, including at a replaced site. -/
theorem clipped_history (hD : D.Prepared) {a : ℕ → ℝ} (ha : ∀ i, 0 < a i)
    (hs : ∀ i < m, a (i+1) ≤ (1+increase D)*a i)
    (h : ∀ i < m, Move D (clipped (a (i+1)) (ha _).le) (X i) (X (i+1)) (N i)) :
    ratio D.q * Radial.faceSum (huber (a m)) (X m).U (X m).sites +
        rate D * ∑ i ∈ range m, Radial.faceSum (due (a i)) (X i).U (X i).sites ≤
      Radial.faceSum (huber (a 0)) (X 0).U (X 0).sites +
        2 * Radial.majorant k * ∑ i ∈ range m, N i := by
  have he := history (r := 1) (F := fun i => clipped (a i) (ha _).le)
    (C := fun i => due (a i)) hD zero_le_one (fun i _ => clipped_pos (ha i))
    (fun i hi => clip_test (ha _) (ha _) (hs i hi))
    (fun i hi => due_le (ha _) (ha _) (hs i hi)) h
  simpa only [one_pow,one_mul,RadialCost.clipped] using he

end Mettapedia.QuantumTheory.YangMills.PuncturedGauge.RadialCover
