import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A lower bound from the wave operator on a null profile

Use light coordinates u, v and two transverse coordinates y, z. A leading
power under boosts has the form u^l H(uv - y² - z²). For a Laplace transform
on the forward cone, the wave operator is nonnegative and the derivative
along u is nonpositive. We compute both on the ray (1,q,0,0) and turn their
signs into a sharp comparison between two radii.
-/

set_option autoImplicit false
noncomputable section

open Set Filter
open scoped Topology

namespace Mettapedia.Analysis.NullProfile

/-- The factor retained after extracting a power of one null coordinate. -/
def profile (l : ℕ) (H : ℝ → ℝ) (u v y z : ℝ) : ℝ := u^l * H (u*v - y^2 - z^2)

/-- The four-dimensional wave operator in light coordinates on the ray. -/
def wave (f : ℝ → ℝ → ℝ → ℝ → ℝ) (q : ℝ) : ℝ :=
  4 * deriv (fun u => deriv (fun v => f u v 0 0) q) 1 -
    deriv (deriv (fun y => f 1 q y 0)) 0 - deriv (deriv (fun z => f 1 q 0 z)) 0

variable {l : ℕ} {H : ℝ → ℝ} {q : ℝ}

theorem slope (l : ℕ) (h : DifferentiableAt ℝ H q) :
    deriv (fun u => profile l H u q 0 0) 1 = l * H q + q * deriv H q := by
  have hd : HasDerivAt (fun u => H (u*q)) (deriv H q * q) 1 := by
    have hh : HasDerivAt H (deriv H q) (1*q) := by simpa using h.hasDerivAt
    simpa [Function.comp_def] using hh.comp 1 ((hasDerivAt_id' (1:ℝ)).mul_const q)
  simpa [profile, mul_comm q] using (((hasDerivAt_id' (1:ℝ)).fun_pow l).fun_mul hd).deriv

private lemma transverse (hq : 0 < q) (h : DifferentiableOn ℝ H (Ioi 0))
    (h' : DifferentiableAt ℝ (deriv H) q) :
    deriv (deriv (fun y : ℝ => H (q - y^2))) 0 = -2 * deriv H q := by
  have hd (y : ℝ) :
      HasDerivAt (fun x : ℝ => q - x^2) (-2*y) y := by
    simpa using (((hasDerivAt_id' y).pow 2).const_sub q)
  have he : deriv (fun y : ℝ => H (q - y^2)) =ᶠ[𝓝 0]
      (fun y => deriv H (q - y^2) * (-2*y)) := by
    have hi : q - (0:ℝ)^2 ∈ Ioi (0:ℝ) := by simpa using hq
    filter_upwards [(hd 0).continuousAt (isOpen_Ioi.mem_nhds (x := q - (0:ℝ)^2) hi)] with y hy
    have hcomp := (h.differentiableAt (isOpen_Ioi.mem_nhds (x := q - y^2) hy)).hasDerivAt.comp (h := fun y : ℝ => q-y^2) y (hd y)
    simpa only [Function.comp_def] using! hcomp.deriv
  have hp : HasDerivAt (deriv H) (deriv (deriv H) q) (q - (0:ℝ)^2) := by
    simpa using h'.hasDerivAt
  rw [he.deriv_eq]
  simpa [Function.comp_def, mul_comm] using ((hp.comp (h := fun y : ℝ => q-y^2) 0 (hd 0)).fun_mul
    ((hasDerivAt_id' (0:ℝ)).const_mul (-2))).deriv

theorem wave_eq (l : ℕ) (hq : 0 < q) (h : DifferentiableOn ℝ H (Ioi 0))
    (h' : DifferentiableAt ℝ (deriv H) q) :
    wave (profile l H) q = 4 * (q * deriv (deriv H) q + (l+2) * deriv H q) := by
  have he : (fun u : ℝ => deriv (fun v => profile l H u v 0 0) q) =ᶠ[𝓝 1]
      (fun u => u^(l+1) * deriv H (u*q)) := by
    filter_upwards [Ioi_mem_nhds (zero_lt_one (α := ℝ))] with u hu
    have hh := h.differentiableAt (isOpen_Ioi.mem_nhds (x := u * q) (mul_pos hu hq))
    simpa [profile, pow_succ, mul_assoc, mul_comm, mul_left_comm] using
      ((hh.hasDerivAt.comp q ((hasDerivAt_id' q).const_mul u)).const_mul (u^l)).deriv
  have hd : HasDerivAt (fun u => deriv H (u*q)) (deriv (deriv H) q * q) 1 := by
    have hh : HasDerivAt (deriv H) (deriv (deriv H) q) (1*q) := by simpa using h'.hasDerivAt
    simpa [Function.comp_def] using hh.comp 1 ((hasDerivAt_id' (1:ℝ)).mul_const q)
  unfold wave
  rw [he.deriv_eq, (((hasDerivAt_id' (1:ℝ)).fun_pow (l+1)).fun_mul hd).deriv]
  simp only [profile, zero_pow (by decide : 2 ≠ 0), sub_zero, one_pow, one_mul, Nat.cast_add,
    Nat.cast_one, transverse hq h h']
  ring


private def rate (l : ℕ) (H : ℝ → ℝ) (s : ℝ) :=
  (l+1:ℝ) * H s + s * deriv H s

private lemma hasDerivAt_rate (l : ℕ) (h : DifferentiableAt ℝ H q)
    (h' : DifferentiableAt ℝ (deriv H) q) :
    HasDerivAt (rate l H) (q * deriv (deriv H) q + (l+2) * deriv H q) q := by
  convert! (h.hasDerivAt.const_mul (l+1:ℝ)).fun_add
    ((hasDerivAt_id' q).fun_mul h'.hasDerivAt) using 1
  ring

private lemma comparison_deriv (l : ℕ) (c : ℝ) (h : DifferentiableAt ℝ H q) :
    HasDerivAt (fun s => s^(l+1) * ((l+1:ℝ)*H s - c))
      ((l+1:ℝ) * q^l * (rate l H q - c)) q := by
  convert! ((hasDerivAt_id' q).fun_pow (l+1)).fun_mul
    ((h.hasDerivAt.const_mul (l+1:ℝ)).sub_const c) using 1
  simp only [rate, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]
  ring

/-- Two-radius comparison. Only one sign along the null direction is needed,
at the larger squared radius. The wave inequality is used on the interval. -/
theorem comparison (l : ℕ) (h : DifferentiableOn ℝ H (Ioi 0))
    (h' : DifferentiableOn ℝ (deriv H) (Ioi 0)) {a : ℝ} (hq : 0 < q) (hqa : q ≤ a)
    (hs : deriv (fun u => profile l H u a 0 0) 1 ≤ 0)
    (hw : ∀ s ∈ Icc q a, 0 ≤ wave (profile l H) s) :
    (l * a^(l+1) + q^(l+1)) * H a ≤ (l+1:ℝ) * q^(l+1) * H q := by
  have hp (s : ℝ) (hs : s ∈ Icc q a) : 0 < s := hq.trans_le hs.1
  have hd (s : ℝ) (hs : s ∈ Icc q a) :=
    h.differentiableAt (isOpen_Ioi.mem_nhds (hp s hs))
  have hd' (s : ℝ) (hs : s ∈ Icc q a) :=
    h'.differentiableAt (isOpen_Ioi.mem_nhds (hp s hs))
  have hr (s : ℝ) (hs : s ∈ Icc q a) := hasDerivAt_rate l (hd s hs) (hd' s hs)
  have hm : MonotoneOn (rate l H) (Icc q a) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun z hz => (hr z hz).continuousAt.continuousWithinAt)
      (fun z hz => (hr z (interior_subset hz)).differentiableAt.differentiableWithinAt) ?_
    intro z hz
    have hz' := interior_subset hz
    have hn := hw z hz'
    rw [wave_eq l (hp z hz') h (hd' z hz')] at hn
    rw [(hr z hz').deriv]
    linarith
  have ha := right_mem_Icc.mpr hqa
  have htop : rate l H a ≤ H a := by
    rw [slope l (hd a ha)] at hs
    unfold rate
    linarith
  have hc (s : ℝ) (hs : s ∈ Icc q a) := comparison_deriv l (H a) (hd s hs)
  have hm' : AntitoneOn (fun s => s^(l+1) * ((l+1:ℝ)*H s - H a)) (Icc q a) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun z hz => (hc z hz).continuousAt.continuousWithinAt)
      (fun z hz => (hc z (interior_subset hz)).differentiableAt.differentiableWithinAt) ?_
    intro z hz
    have hz' := interior_subset hz
    rw [(hc z hz').deriv]
    have := hp z hz'
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (sub_nonpos.mpr ((hm hz' ha hz'.2).trans htop))
  have hbound := hm' (left_mem_Icc.mpr hqa) ha hqa
  dsimp only at hbound
  linear_combination hbound

end Mettapedia.Analysis.NullProfile
