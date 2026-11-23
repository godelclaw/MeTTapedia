import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedClassical
import Mettapedia.QuantumTheory.YangMills.WilsonGeneratedInputFisher

/-!
# Crossing links of a rooted averaged kernel

For each coarse link, the sixteen paths split into pairs using the same
crossing link and two within-cell links. With the within-cell links fixed,
the mean is affine in the eight crossing variables in that row. The
global derivative bound of the normalized outgoing kernel leaves an
inward slope of at least `s/2` from a matching incoming kernel of mean
length at least `3/4`.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open Finset MeasureTheory
open scoped Classical Quaternion InnerProductSpace ContDiff

namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedOddRows

open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge MaxwellAveragedBlock
open WilsonMaxwellBlock (parity)
open ContinuousLinearMap
open SU2WilsonBlockPilot SU2WilsonCoordinates SU2WilsonAveragedPaths
open SU2WilsonAveragedClassical SU2WilsonAveragedKernel WilsonKernelGlobalJets
open WilsonGeneratedInputFisher WilsonBlockElimination

abbrev CrossingOffset (μ : Fin 4) := {ε : Cell 4 // ε μ = 1}

def withinOffset (μ : Fin 4) (ε : CrossingOffset μ) : Cell 4 :=
  Function.update ε.val μ 0

def offsetEquiv (μ : Fin 4) : Cell 4 ≃ Fin 2 × CrossingOffset μ where
  toFun ε := (ε μ, ⟨Function.update ε μ 1, Function.update_self _ _ _⟩)
  invFun z := Function.update z.2.val μ z.1
  left_inv ε := by
    funext i
    by_cases hi : i = μ
    · subst i
      simp
    · simp [Function.update_of_ne hi]
  right_inv z := by
    apply Prod.ext
    · simp
    · apply Subtype.ext
      funext i
      by_cases hi : i = μ
      · subst i
        simp [z.2.property]
      · simp [Function.update_of_ne hi]

lemma card_crossingOffset (μ : Fin 4) : Fintype.card (CrossingOffset μ) = 8 := by
  have h := Fintype.card_congr (offsetEquiv μ)
  change Fintype.card (Fin 4 → Fin 2) = Fintype.card (Fin 2 × CrossingOffset μ) at h
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod] at h
  norm_num at h
  omega

def crossingLink {n : ℕ} (l : Link 4 n) (ε : CrossingOffset l.2) :
    Link 4 (doubleIndex n) := (cellPoint l.1 ε.val, l.2)

def withinLink {n : ℕ} (l : Link 4 n) (ε : CrossingOffset l.2) :
    Link 4 (doubleIndex n) := (cellPoint l.1 (withinOffset l.2 ε), l.2)

lemma cellPoint_within_add {n : ℕ} (x : Site 4 n) (μ : Fin 4)
    (ε : CrossingOffset μ) :
    cellPoint x (withinOffset μ ε) + step μ = cellPoint x ε.val := by
  have h : cellOffset (n := n) (withinOffset μ ε) + step μ = cellOffset ε.val := by
    funext i
    by_cases hi : i = μ
    · subst i
      simp [cellOffset, withinOffset, step, ε.property]
    · simp [cellOffset, withinOffset, step, hi]
  simp only [cellPoint, add_assoc, h]

/-- The crossed links from distinct rows cannot coincide. -/
theorem crossingLink_injective (n : ℕ) :
    Function.Injective (fun z : (l : Link 4 n) × CrossingOffset l.2 =>
      crossingLink z.1 z.2) := by
  rintro ⟨⟨x, μ⟩, ε⟩ ⟨⟨y, ν⟩, δ⟩ h
  have hμ : μ = ν := congrArg Prod.snd h
  subst ν
  have hs : (x, ε.val) = (y, δ.val) :=
    (cellPoint_bijective 4 n).1 (congrArg Prod.fst h)
  have hx : x = y := congrArg Prod.fst hs
  subst y
  have he : ε = δ := Subtype.ext (congrArg Prod.snd hs)
  subst δ
  rfl

lemma crossingLink_not_tree {n : ℕ} (l : Link 4 n) (ε : CrossingOffset l.2) :
    ¬ IsTree (crossingLink l ε) := by
  intro ht
  have hp := congrArg Fin.val ht.1
  change (parity (cellPoint l.1 ε.val) l.2).val = 0 at hp
  simp only [parity, Fin.val_mk, val_cellPoint, ε.property, Fin.val_one] at hp
  omega

/-- Pair the offsets according to their bit in the link direction. Each
pair has exactly the same crossing link, including at the periodic seam. -/
theorem rooted_mean_eq_crossing_sum {n : ℕ} (U : Link 4 (doubleIndex n) → SU2)
    (hU : gaugeFix U = U) (l : Link 4 n) :
    mean U l = (1/16 : ℝ) • ∑ ε : CrossingOffset l.2,
      (quaternion (U (withinLink l ε)) * quaternion (U (crossingLink l ε)) +
        quaternion (U (crossingLink l ε)) *
          quaternion (U (withinLink (l.1 + step l.2, l.2) ε))) := by
  unfold mean
  congr 1
  rw [← (offsetEquiv l.2).symm.sum_comp (fun ε => quaternion (path U l ε))]
  rw [Fintype.sum_prod_type, sum_comm]
  apply sum_congr rfl
  intro ε _
  rw [Fin.sum_univ_two]
  have h0 : (offsetEquiv l.2).symm (0, ε) = withinOffset l.2 ε := rfl
  have h1 : (offsetEquiv l.2).symm (1, ε) = ε.val := by
    funext i
    change Function.update ε.val l.2 1 i = ε.val i
    by_cases hi : i = l.2
    · subst i
      simp [ε.property]
    · simp [Function.update_of_ne hi]
  have hnext : cellPoint l.1 ε.val + step l.2 =
      cellPoint (l.1 + step l.2) (withinOffset l.2 ε) := by
    rw [cellPoint_step, cellPoint_within_add]
  rw [h0, h1, path_eq_gaugeFix_pair, path_eq_gaugeFix_pair, hU,
    cellPoint_within_add, hnext, quaternion_mul, quaternion_mul]
  rfl

/-- The linear coefficient of one crossing link in the actual row. -/
def crossingCoefficient (a b : SU2) : ℍ →L[ℝ] ℍ :=
  (1/16 : ℝ) • ((quaternionLeft a).toContinuousLinearMap +
    (quaternionRight b).toContinuousLinearMap)

lemma norm_crossingCoefficient_le (a b : SU2) : ‖crossingCoefficient a b‖ ≤ 1/8 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro d
  change ‖(1/16 : ℝ) • (quaternion a * d + d * quaternion b)‖ ≤ _
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/16)]
  apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)).trans
  rw [norm_mul, norm_mul, norm_quaternion, norm_quaternion, one_mul, mul_one]
  ring_nf
  rfl

/-- Cost which varies when one free crossing link moves. All other row
links, both within-cell coefficients, and the retained link are fixed. -/
def crossingCost (s : ℝ) (incoming background : ℍ) (a b v : SU2) (q : ℍ) : ℝ :=
  -s * ⟪incoming, q⟫_ℝ + relativeKernelCost s (background + crossingCoefficient a b q) v

lemma crossingCost_fderiv (s : ℝ) (incoming background : ℍ) (a b v : SU2) (q : ℍ) :
    fderiv ℝ (crossingCost s incoming background a b v) q =
      (-s) • innerSL ℝ incoming +
        (fderiv ℝ (fun m : ℍ => relativeKernelCost s m v)
          (background + crossingCoefficient a b q)).comp (crossingCoefficient a b) := by
  have hK : Differentiable ℝ (fun m : ℍ => relativeKernelCost s m v) := by
    simp_rw [relativeKernelCost_log]
    have hL := ((SU2WilsonAveragedStein.contDiff_Z s).log
      (fun m => (Z_pos s m).ne')).differentiable (by simp)
    exact ((((innerSL ℝ (quaternion v)).differentiable).const_mul (-s)).add hL).add_const _
  have he : HasFDerivAt (fun q' => background + crossingCoefficient a b q')
      (crossingCoefficient a b) q := (crossingCoefficient a b).hasFDerivAt.const_add background
  exact ((((innerSL ℝ incoming).hasFDerivAt).const_mul (-s)).add
    ((hK _).hasFDerivAt.comp q he)).fderiv

/-- The outgoing normalization and its tilt together exert at most
`s/4` in a single crossing direction, independently of the row mean. -/
theorem crossing_outgoing_deriv_norm_le {s : ℝ} (hs : 0 ≤ s)
    (q : ℍ) (a b v : SU2) :
    ‖(fderiv ℝ (fun m : ℍ => relativeKernelCost s m v) q).comp
        (crossingCoefficient a b)‖ ≤ s/4 := by
  rw [relativeKernelCost_fderiv]
  have hpair : ‖(-s) • innerSL ℝ (quaternion v)‖ = s := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hs, innerSL_apply_norm,
      norm_quaternion, mul_one]
  have h := (norm_add_le ((-s) • innerSL ℝ (quaternion v)) _).trans
    (add_le_add hpair.le (by simpa [abs_of_nonneg hs] using norm_logZ_fderiv s q))
  apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
  calc
    _ ≤ (2*s) * (1/8) := mul_le_mul (by linarith only [h]) (norm_crossingCoefficient_le a b)
      (norm_nonneg (crossingCoefficient a b)) (by positivity)
    _ = s/4 := by ring

/-- At a regular incoming mean, the full exact cost strictly decreases
in the incoming radial direction, globally in all crossing variables.
The (3/4) threshold is imposed on the incoming center only. -/
theorem crossingCost_inward_slope {s r : ℝ} (hs : 0 ≤ s) (hr : (3/4 : ℝ) ≤ r)
    (v₀ a b v : SU2) (background q : ℍ) :
    fderiv ℝ (crossingCost s (r • quaternion v₀) background a b v) q (quaternion v₀)
      ≤ -s/2 := by
  rw [crossingCost_fderiv]
  have hd := ContinuousLinearMap.le_opNorm
    ((fderiv ℝ (fun m : ℍ => relativeKernelCost s m v)
      (background + crossingCoefficient a b q)).comp (crossingCoefficient a b)) (quaternion v₀)
  rw [norm_quaternion, mul_one, Real.norm_eq_abs] at hd
  have hh := (le_abs_self _).trans (hd.trans
    (crossing_outgoing_deriv_norm_le hs (background + crossingCoefficient a b q) a b v))
  change -s * ⟪r • quaternion v₀, quaternion v₀⟫_ℝ + _ ≤ -s/2
  simp only [real_inner_smul_left, real_inner_self_eq_norm_sq, norm_quaternion, one_pow, mul_one]
  have hs' := mul_le_mul_of_nonneg_left hr hs
  refine (add_le_add_right hh (-s*r)).trans ?_
  linarith only [hs']

/-- The exact diagonal Hessian has its variance sign and the sharp
global bound from the squared mark, including at a vanishing center. -/
theorem logZ_diagonal_bounds (s : ℝ) (q d : ℍ) :
    0 ≤ fderiv ℝ (fderiv ℝ (fun m : ℍ => Real.log (Z s m))) q d d ∧
      fderiv ℝ (fderiv ℝ (fun m : ℍ => Real.log (Z s m))) q d d ≤ s^2 * ‖d‖^2 := by
  rw [logZ_hessian]
  refine ⟨rowFisher_nonneg s q d, mul_le_mul_of_nonneg_left ?_ (sq_nonneg s)⟩
  let F := pairingMark d
  let G := ContinuousMap.const SU2 (‖d‖ ^ 2)
  have hm := expectation_mono (volume : Measure SU2) (weight s q) (F * F) G
    (weight_pos s q) (fun v => by
      change (pairing v d) * (pairing v d) ≤ ‖d‖ ^ 2
      have h := (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr (abs_pairing_le v d)
      rw [sq_abs] at h
      simpa only [pow_two] using h)
  have hG : expectation (volume : Measure SU2) (weight s q) G = ‖d‖ ^ 2 := by
    unfold expectation
    simp only [G, ContinuousMap.const_apply, mul_comm (weight s q _)]
    rw [integral_const_mul, mul_div_assoc]
    change ‖d‖ ^ 2 * (Z s q / Z s q) = _
    rw [div_self (Z_pos s q).ne', mul_one]
  rw [hG] at hm
  change covariance volume (weight s q) F F ≤ ‖d‖ ^ 2
  rw [covariance]
  nlinarith only [hm, sq_nonneg (expectation (volume : Measure SU2) (weight s q) F)]

/-- Convex support of the complete outgoing cost on any affine line. -/
theorem outgoing_support (s : ℝ) (v : SU2) (q d : ℍ) :
    relativeKernelCost s q v + fderiv ℝ (fun m : ℍ => relativeKernelCost s m v) q d
      ≤ relativeKernelCost s (q+d) v := by
  let f (t : ℝ) := Real.log (Z s (q+t • d))
  let g (m : ℍ) := Real.log (Z s m)
  have hg : ContDiff ℝ ω g := (SU2WilsonAveragedStein.contDiff_Z s).log
    (fun m => (Z_pos s m).ne')
  have hcurve : ContDiff ℝ ω (fun t : ℝ => q+t • d) := by fun_prop
  have hf : ContDiff ℝ ω f := hg.comp hcurve
  have hline (t : ℝ) : HasDerivAt (fun u : ℝ => q+u • d) d t := by
    simpa using ((hasDerivAt_id t).smul_const d).const_add q
  have hfirst (t : ℝ) : HasDerivAt f (fderiv ℝ g (q+t • d) d) t := by
    exact ((hg.differentiable (by simp) (q+t • d)).hasFDerivAt.comp_hasDerivAt t (hline t))
  have hsecond (t : ℝ) :
      deriv (deriv f) t = fderiv ℝ (fderiv ℝ g) (q+t • d) d d := by
    have he : deriv f = fun u => fderiv ℝ g (q+u • d) d :=
      funext fun u => (hfirst u).deriv
    rw [he]
    have hg' := (hg.fderiv_right (m:=ω) (by simp)).differentiable (by simp)
    have hgd := (hg' (q+t • d)).hasFDerivAt.clm_apply (hasFDerivAt_const d (q+t • d))
    simpa only [Function.comp_def, comp_zero, zero_add, flip_apply] using
      (hgd.comp_hasDerivAt t (hline t)).deriv
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by simp)
  have hc : ConvexOn ℝ Set.univ f := convexOn_of_deriv2_nonneg'
    convex_univ (hf.differentiable (by simp)).differentiableOn
    hf2.differentiable_deriv_two.differentiableOn
    (fun t _ => by
      change 0 ≤ deriv (deriv f) t
      rw [hsecond]
      exact (logZ_diagonal_bounds s _ _).1)
  have hb := hc.le_slope_of_hasDerivAt (Set.mem_univ (0:ℝ)) (Set.mem_univ (1:ℝ))
    zero_lt_one (hfirst 0)
  simp only [slope_def_field, sub_zero, div_one, f, g, one_smul, zero_smul, add_zero] at hb
  rw [relativeKernelCost_fderiv, relativeKernelCost_log, relativeKernelCost_log]
  let D := (fderiv ℝ (fun m : ℍ => Real.log (Z s m)) q) d
  change _ + ((-s) * pairing v d + D) ≤ _
  change D ≤ _ at hb
  simp only [pairing, inner_add_right]
  linarith only [hb]

/-- Fixed crossing pins can contribute an arbitrary constant to the
outgoing center. The free crossing links enter through these columns. -/
def rowCenter {I : Type*} [Fintype I] (c : ℍ) (a b : I → SU2) (u : I → ℍ) : ℍ :=
  c + ∑ i, crossingCoefficient (a i) (b i) (u i)

/-- Cost of the two adjacent normalized kernels, up to terms that are
constant on the specified crossing fiber. -/
def rowCost {I : Type*} [Fintype I] (s : ℝ) (incoming : I → ℍ) (c : ℍ)
    (a b : I → SU2) (v : SU2) (u : I → ℍ) : ℝ :=
  (-s) * (∑ i, ⟪incoming i, u i⟫_ℝ) + relativeKernelCost s (rowCenter c a b u) v

/-- An inward stationary normal gives a squared-chord barrier on the
whole product of spheres. There is no annulus condition on the
outgoing center. -/
theorem row_chord_barrier {I : Type*} [Fintype I] {s : ℝ}
    (incoming : I → ℍ) (c : ℍ) (a b : I → SU2) (v : SU2)
    (u₀ u : I → SU2) (k : I → ℝ) (hk : ∀ i, s/2 ≤ k i)
    (hstationary : ∀ i (d : ℍ),
      (-s) * ⟪incoming i, d⟫_ℝ +
        fderiv ℝ (fun m : ℍ => relativeKernelCost s m v)
          (rowCenter c a b (fun j => quaternion (u₀ j))) (crossingCoefficient (a i) (b i) d)
        = (-k i) * ⟪quaternion (u₀ i), d⟫_ℝ) :
    rowCost s incoming c a b v (fun i => quaternion (u₀ i)) +
        (s/4) * ∑ i, ‖quaternion (u i) - quaternion (u₀ i)‖ ^ 2 ≤
      rowCost s incoming c a b v (fun i => quaternion (u i)) := by
  let d (i : I) := quaternion (u i) - quaternion (u₀ i)
  let q₀ := rowCenter c a b (fun i => quaternion (u₀ i))
  let L := fderiv ℝ (fun m : ℍ => relativeKernelCost s m v) q₀
  have he : q₀ + ∑ i, crossingCoefficient (a i) (b i) (d i) =
      rowCenter c a b (fun i => quaternion (u i)) := by
    simp only [q₀, rowCenter, d, map_sub, sum_sub_distrib]
    abel
  have hK := outgoing_support s v q₀ (∑ i, crossingCoefficient (a i) (b i) (d i))
  rw [he] at hK
  change _ + L (∑ i, crossingCoefficient (a i) (b i) (d i)) ≤ _ at hK
  rw [map_sum] at hK
  have hp (i : I) :
      (s/4) * ‖d i‖^2 ≤ (-s) * ⟪incoming i, d i⟫_ℝ +
        L (crossingCoefficient (a i) (b i) (d i)) := by
    rw [hstationary]
    have hh : -⟪quaternion (u₀ i), d i⟫_ℝ = ‖d i‖ ^ 2 / 2 := by
      simp only [d, inner_sub_right, real_inner_self_eq_norm_sq, norm_quaternion, one_pow,
        norm_sub_sq_real]
      rw [real_inner_comm (quaternion (u₀ i)) (quaternion (u i))]
      ring
    have heq : (-k i) * ⟪quaternion (u₀ i), d i⟫_ℝ = (k i / 2) * ‖d i‖ ^ 2 := by
      linarith only [congrArg (fun x : ℝ => k i * x) hh]
    rw [heq]
    exact mul_le_mul_of_nonneg_right (by linarith only [hk i]) (sq_nonneg _)
  have hh := sum_le_sum (s:=univ) (fun i _ => hp i)
  simp only [sum_add_distrib, ← mul_sum, d, inner_sub_right, sum_sub_distrib] at hh
  unfold rowCost
  nlinarith only [hK, hh]

end Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedOddRows
