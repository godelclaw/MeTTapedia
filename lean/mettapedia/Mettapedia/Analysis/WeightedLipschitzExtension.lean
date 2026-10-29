/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Matrix.Mul

/-!
# Bounded extensions with coordinatewise Lipschitz bounds

A real function on any subset of a finite product admits a bounded continuous
extension preserving its weighted sum-of-coordinate-distances bound. Zero
weights are allowed. The construction uses the real Lipschitz extension
theorem on the induced pseudometric, followed by interval projection.

The final coordinatewise bound keeps its original weights. The sum of all
weights is used only to establish continuity in the usual product topology.
Consequently a bound that grows with the number of coordinates need not be
charged to a later local comparison. Coordinates with zero weight remain
irrelevant to the extended function.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open Finset Set Matrix
open scoped Classical Topology
namespace Mettapedia.Analysis.WeightedLipschitzExtension
variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]

def weightedDistance (L : ι→ℝ) (x y : ι→E) : ℝ:=∑i,L i*‖x i-y i‖

lemma weightedDistance_self (L : ι→ℝ) (x : ι→E) : weightedDistance L x x=0 := by
  simp [weightedDistance]

lemma weightedDistance_symm (L : ι→ℝ) (x y : ι→E) : weightedDistance L x y=weightedDistance L y x := by
  unfold weightedDistance
  simp only [norm_sub_rev]

lemma weightedDistance_triangle (L : ι→ℝ) (hL : ∀i,0≤L i) (x y z : ι→E) :
    weightedDistance L x z≤weightedDistance L x y+weightedDistance L y z := by
  unfold weightedDistance
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [←mul_add]
  exact mul_le_mul_of_nonneg_left (show ‖x i-z i‖≤‖x i-y i‖+‖y i-z i‖ from by
    simpa only [dist_eq_norm] using dist_triangle (x i) (y i) (z i)) (hL i)

private structure Point (ι E : Type*) where
  value : ι→E

lemma exists_bounded_extension (D : Set (ι→E)) (f : (ι→E)→ℝ)
    (L : ι→ℝ) (hL : ∀i,0≤L i) {K : ℝ} (hK : 0≤K)
    (hbound : ∀x∈D,|f x|≤K)
    (hlip : ∀x∈D,∀y∈D,|f x-f y|≤weightedDistance L x y) :
    ∃g : (ι→E)→ℝ, EqOn f g D ∧ (∀x,|g x|≤K) ∧
      ∀x y,|g x-g y|≤weightedDistance L x y := by
  let : PseudoMetricSpace (Point ι E) := {
    dist:=fun x y=>weightedDistance L x.value y.value
    dist_self:=fun x=>weightedDistance_self L x.value
    dist_comm:=fun x y=>weightedDistance_symm L x.value y.value
    dist_triangle:=fun x y z=>weightedDistance_triangle L hL x.value y.value z.value }
  let D' : Set (Point ι E):=Point.value ⁻¹' D
  let f' : Point ι E→ℝ:=fun x=>f x.value
  have hf : LipschitzOnWith 1 f' D' := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    change |f x.value-f y.value|≤(1:ℝ)*weightedDistance L x.value y.value
    simpa only [one_mul] using hlip x.value hx y.value hy
  obtain ⟨g,hg,he⟩:=hf.extend_real
  let clip : ℝ→ℝ:=fun x=>max (-K) (min K x)
  have hc : LipschitzWith 1 clip := (LipschitzWith.id.const_min K).const_max (-K)
  refine ⟨fun x=>clip (g ⟨x⟩),?_,?_,?_⟩
  · intro x hx
    have hx' : (⟨x⟩ : Point ι E)∈D':=hx
    change f x=clip (g ⟨x⟩)
    have he' : g ⟨x⟩=f x:=(he hx').symm
    rw [he']
    change f x=max (-K) (min K (f x))
    have hh:=abs_le.mp (hbound x hx)
    rw [min_eq_right hh.2,max_eq_right hh.1]
  · intro x
    apply abs_le.mpr
    change -K≤max (-K) (min K (g ⟨x⟩)) ∧ max (-K) (min K (g ⟨x⟩))≤K
    exact ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩
  · intro x y
    have hc':=hc.dist_le_mul (g ⟨x⟩) (g ⟨y⟩)
    have hg':=hg.dist_le_mul (⟨x⟩ : Point ι E) ⟨y⟩
    change |clip (g ⟨x⟩)-clip (g ⟨y⟩)|≤weightedDistance L x y
    have hc'' : |clip (g ⟨x⟩)-clip (g ⟨y⟩)|≤|g ⟨x⟩-g ⟨y⟩|:=by simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using hc'
    have hg'' : |g ⟨x⟩-g ⟨y⟩|≤weightedDistance L x y:=by
      change |g ⟨x⟩-g ⟨y⟩|≤(1:ℝ)*weightedDistance L x y at hg'
      simpa only [one_mul] using hg'
    exact hc''.trans hg''

/-- Zero-weight coordinates cannot affect a function with the stated bound. -/
lemma eq_of_agree_on_weight_support (L : ι→ℝ) (f : (ι→E)→ℝ)
    (hf : ∀x y,|f x-f y|≤weightedDistance L x y) (x y : ι→E)
    (hxy : ∀i,L i≠0→x i=y i) : f x=f y := by
  have hz : weightedDistance L x y=0 := by
    unfold weightedDistance
    apply sum_eq_zero
    intro i _
    by_cases hi : L i=0
    · rw [hi,zero_mul]
    · rw [hxy i hi,sub_self,norm_zero,mul_zero]
  have hh:=hf x y
  rw [hz] at hh
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hh (abs_nonneg _)))

lemma weightedDistance_le_norm (L : ι→ℝ) (hL : ∀i,0≤L i) (x y : ι→E) :
    weightedDistance L x y≤(∑i,L i)*‖x-y‖ := by
  unfold weightedDistance
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (x-y) i) (hL i)

theorem exists_continuous_bounded_extension (D : Set (ι→E)) (f : (ι→E)→ℝ)
    (L : ι→ℝ) (hL : ∀i,0≤L i) {K : ℝ} (hK : 0≤K)
    (hbound : ∀x∈D,|f x|≤K)
    (hlip : ∀x∈D,∀y∈D,|f x-f y|≤weightedDistance L x y) :
    ∃g : (ι→E)→ℝ, Continuous g ∧ EqOn f g D ∧ (∀x,|g x|≤K) ∧
      ∀x y,|g x-g y|≤weightedDistance L x y := by
  obtain ⟨g,he,hb,hg⟩:=exists_bounded_extension D f L hL hK hbound hlip
  refine ⟨g,?_,he,hb,hg⟩
  have hh : LipschitzWith (Real.toNNReal (∑i,L i)) g := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq,Real.toNNReal_of_nonneg (sum_nonneg (fun i _=>hL i)),dist_eq_norm]
    exact (hg x y).trans (weightedDistance_le_norm L hL x y)
  exact hh.continuous

section Scalar
variable [DecidableEq ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

private lemma fderiv_coordinate_expansion (R : (ι→ℝ)→ℝ) (x v : ι→ℝ) :
    fderiv ℝ R x v=∑i,v i*fderiv ℝ R x (Pi.single i 1) := by
  have hv : v=∑i,v i • (Pi.single i (1:ℝ) : ι→ℝ) := by
    funext j
    simp [Pi.single_apply]
  conv_lhs=>rw [hv]
  rw [map_sum]
  apply sum_congr rfl
  intro i _
  rw [map_smul]
  rfl

lemma coordinate_lipschitz (R : (ι→ℝ)→ℝ) (hR : Differentiable ℝ R) (L : ι→ℝ)
    (hgrad : ∀x i,|fderiv ℝ R x (Pi.single i 1)|≤L i) (x v : ι→ℝ) :
    |R (x+v)-R x|≤∑i,L i*|v i| := by
  let f : ℝ→ℝ:=fun t=>R (x+t • v)
  let f' : ℝ→ℝ:=fun t=>fderiv ℝ R (x+t • v) v
  have hd (t : ℝ) : HasDerivAt f (f' t) t := by
    have hr : HasDerivAt (fun t : ℝ=>x+t • v) v t := by
      simpa only [id_eq,one_smul] using ((hasDerivAt_id t).smul_const v).const_add x
    exact (hR _).hasFDerivAt.comp_hasDerivAt t hr
  have hb (t : ℝ) : ‖f' t‖≤∑i,L i*|v i| := by
    dsimp only [f']
    rw [fderiv_coordinate_expansion,Real.norm_eq_abs]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro i _
    rw [abs_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (hgrad _ i) (abs_nonneg _)
  have h:=norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t _=>(hd t).hasDerivWithinAt) (fun t _=>hb t)
  simpa only [f,one_smul,zero_smul,add_zero,Real.norm_eq_abs] using h

omit [DecidableEq ι] [DecidableEq κ] in
lemma matrix_increment_le (R : (ι→ℝ)→ℝ) (L : ι→ℝ) (hL : ∀i,0≤L i)
    (hR : ∀x y,|R x-R y|≤weightedDistance L x y)
    (A : Matrix ι κ ℝ) {a : ℝ} (hcol : ∀j,∑i,L i*|A i j|≤a)
    (x : ι→ℝ) (y : κ→ℝ) :
    |R (x+A*ᵥy)-R x|≤a*(∑j,|y j|) := by
  apply (hR (x+A*ᵥy) x).trans
  simp only [weightedDistance,Pi.add_apply,add_sub_cancel_left,Real.norm_eq_abs]
  calc
    _≤∑i,L i*(∑j,|A i j| * |y j|) := by
      apply sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (hL i)
      exact (abs_sum_le_sum_abs _ _).trans_eq (by simp only [abs_mul])
    _=∑j,(∑i,L i*|A i j|)*|y j| := by
      simp only [mul_sum,sum_mul,mul_assoc]
      exact sum_comm
    _≤∑j,a*|y j| := sum_le_sum (fun j _=>mul_le_mul_of_nonneg_right (hcol j) (abs_nonneg _))
    _=_:=by rw [mul_sum]

omit [DecidableEq κ] in
lemma matrix_coordinate_lipschitz (R : (ι→ℝ)→ℝ) (hR : Differentiable ℝ R)
    (L : ι→ℝ) (hL : ∀i,0≤L i) (hgrad : ∀x i,|fderiv ℝ R x (Pi.single i 1)|≤L i)
    (A : Matrix ι κ ℝ) {a : ℝ} (hcol : ∀j,∑i,L i*|A i j|≤a)
    (x : ι→ℝ) (y : κ→ℝ) :
    |R (x+A*ᵥy)-R x|≤a*(∑j,|y j|) := by
  apply matrix_increment_le R L hL _ A hcol x y
  intro u v
  have h:=coordinate_lipschitz R hR L hgrad v (u-v)
  simpa only [add_sub_cancel,weightedDistance,Pi.sub_apply,Real.norm_eq_abs] using h

end Scalar

end Mettapedia.Analysis.WeightedLipschitzExtension
