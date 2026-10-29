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
On a convex domain, local derivative bounds yield supported bounded
completions. Completing a finite interaction family preserves each support
and the per-coordinate sum of its Lipschitz weights. The extensive value
bound stays separate from this local row budget.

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

section Differentiable
variable [DecidableEq ι] [NormedSpace ℝ E]

omit [DecidableEq ι] in
theorem lipschitz_on_convex_of_fderiv (D : Set (ι→E)) (hD : Convex ℝ D)
    (f : (ι→E)→ℝ) (L : ι→ℝ)
    (hf : ∀x∈D,DifferentiableAt ℝ f x)
    (hgrad : ∀x∈D,∀v,|fderiv ℝ f x v|≤weightedDistance L v 0)
    (x : ι→E) (hx : x∈D) (y : ι→E) (hy : y∈D) :
    |f y-f x|≤weightedDistance L y x := by
  let v:=y-x
  let g : ℝ→ℝ:=fun t=>f (x+t • v)
  let g' : ℝ→ℝ:=fun t=>fderiv ℝ f (x+t • v) v
  have hmem (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : x+t • v∈D := by
    have hh:=hD hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring : (1-t)+t=1)
    convert hh using 1; dsimp only [v]; module
  have hd (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : HasDerivAt g (g' t) t := by
    have hr : HasDerivAt (fun t : ℝ=>x+t • v) v t := by
      simpa only [id_eq,one_smul] using ((hasDerivAt_id t).smul_const v).const_add x
    exact (hf _ (hmem t ht)).hasFDerivAt.comp_hasDerivAt t hr
  have hh:=norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t ht=>(hd t ht).hasDerivWithinAt)
    (fun t ht=>show ‖g' t‖≤weightedDistance L v 0 from
      hgrad _ (hmem t (Ico_subset_Icc_self ht)) v)
  simpa only [g,v,one_smul,zero_smul,add_zero,add_sub_cancel,
    Real.norm_eq_abs,weightedDistance,Pi.zero_apply,sub_zero,Pi.sub_apply] using hh

lemma fderiv_single_zero_of_local (f : (ι→E)→ℝ) (S : Finset ι)
    (hloc : ∀x y,(∀i∈S,x i=y i)→f x=f y)
    (x : ι→E) (hf : DifferentiableAt ℝ f x) (i : ι) (hi : i∉S) (v : E) :
    fderiv ℝ f x (Pi.single i v)=0 := by
  have he : (fun t : ℝ=>f (x+t • (Pi.single i v : ι→E)))=(fun _ : ℝ=>f x) := by
    funext t
    apply hloc
    intro j hj
    have hji : j≠i:=by intro h;subst j;exact hi hj
    simp [hji]
  have hr : HasDerivAt (fun t : ℝ=>x+t • (Pi.single i v : ι→E)) (Pi.single i v) 0 := by
    simpa only [id_eq,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const (Pi.single i v)).const_add x
  have hf' : HasFDerivAt f (fderiv ℝ f x) (x+(0:ℝ) • (Pi.single i v : ι→E)):=by
    simpa only [zero_smul,add_zero] using hf.hasFDerivAt
  have hh:=hf'.comp_hasDerivAt 0 hr
  change HasDerivAt (fun t : ℝ=>f (x+t • (Pi.single i v : ι→E))) _ 0 at hh
  rw [he] at hh
  exact hh.unique (hasDerivAt_const (0:ℝ) (f x))

theorem local_fderiv_bound (f : (ι→E)→ℝ) (S : Finset ι)
    (hloc : ∀x y,(∀i∈S,x i=y i)→f x=f y)
    (x : ι→E) (hf : DifferentiableAt ℝ f x) {K : ℝ}
    (hK : 0≤K) (hgrad : ‖fderiv ℝ f x‖≤K) (v : ι→E) :
    |fderiv ℝ f x v|≤weightedDistance (fun i=>if i∈S then K else 0) v 0 := by
  have he : (∑i,Pi.single i (v i) : ι→E)=v:=univ_sum_single _
  calc
    _=|∑i,fderiv ℝ f x (Pi.single i (v i))|:=by rw [←map_sum,he]
    _≤∑i,|fderiv ℝ f x (Pi.single i (v i))|:=abs_sum_le_sum_abs _ _
    _≤weightedDistance (fun i=>if i∈S then K else 0) v 0 := by
      unfold weightedDistance
      apply sum_le_sum
      intro i _
      by_cases hi : i∈S
      · simp only [hi,ite_true,Pi.zero_apply,sub_zero]
        have hs : ‖(Pi.single i (v i) : ι→E)‖≤‖v i‖ := by
          apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
          intro j
          by_cases hji : j=i <;> simp [hji]
        exact ((fderiv ℝ f x).le_opNorm _).trans
          (mul_le_mul hgrad hs (norm_nonneg _) hK)
      · simp only [hi,ite_false,zero_mul,fderiv_single_zero_of_local f S hloc x hf i hi,abs_zero,le_refl]

theorem exists_local_completion (D : Set (ι→E)) (hD : Convex ℝ D)
    (f : (ι→E)→ℝ) (S : Finset ι)
    (hloc : ∀x y,(∀i∈S,x i=y i)→f x=f y)
    {K M : ℝ} (hK : 0≤K) (hM : 0≤M)
    (hf : ∀x∈D,DifferentiableAt ℝ f x)
    (hgrad : ∀x∈D,‖fderiv ℝ f x‖≤K) (hbound : ∀x∈D,|f x|≤M) :
    ∃F : C(ι→E,ℝ),EqOn f F D ∧ (∀x,|F x|≤M) ∧
      (∀x y,|F x-F y|≤weightedDistance (fun i=>if i∈S then K else 0) x y) ∧
      (∀x y,(∀i∈S,x i=y i)→F x=F y) := by
  let L : ι→ℝ:=fun i=>if i∈S then K else 0
  have hL : ∀i,0≤L i:=fun i=>by dsimp only [L];split_ifs <;> positivity
  have hlip : ∀x∈D,∀y∈D,|f x-f y|≤weightedDistance L x y := by
    intro x hx y hy
    exact lipschitz_on_convex_of_fderiv D hD f L hf
      (fun z hz v=>local_fderiv_bound f S hloc z (hf z hz) hK (hgrad z hz) v) y hy x hx
  obtain ⟨F,hC,hF,hB,hLip⟩:=exists_continuous_bounded_extension D f L hL hM hbound hlip
  refine ⟨⟨F,hC⟩,hF,hB,hLip,?_⟩
  intro x y hxy
  apply eq_of_agree_on_weight_support L F hLip
  intro i hi
  have him : i∈S := by by_contra hn;simp [L,hn] at hi
  exact hxy i him

/-- Completing each actual local interaction preserves its support and
the per-coordinate row budget. The extensive value bound is separate. -/
theorem exists_family_completion {P : Type*} [Fintype P]
    (D : Set (ι→E)) (hD : Convex ℝ D) (f : P→(ι→E)→ℝ) (S : P→Finset ι)
    (hloc : ∀p x y,(∀i∈S p,x i=y i)→f p x=f p y)
    (K M : P→ℝ) (hK : ∀p,0≤K p) (hM : ∀p,0≤M p)
    (hf : ∀p,∀x∈D,DifferentiableAt ℝ (f p) x)
    (hgrad : ∀p,∀x∈D,‖fderiv ℝ (f p) x‖≤K p) (hbound : ∀p,∀x∈D,|f p x|≤M p)
    (L : ι→ℝ) (hrow : ∀i,(∑p,if i∈S p then K p else 0)≤L i) :
    ∃F : P→C(ι→E,ℝ),
      (∀p,EqOn (f p) (F p) D) ∧
      (∀p x,|F p x|≤M p) ∧
      (∀p x y,(∀i∈S p,x i=y i)→F p x=F p y) ∧
      (∀x,|∑p,F p x|≤∑p,M p) ∧
      ∀x y,|(∑p,F p x)-(∑p,F p y)|≤weightedDistance L x y := by
  have hex (p : P) := exists_local_completion D hD (f p) (S p) (hloc p)
    (hK p) (hM p) (hf p) (hgrad p) (hbound p)
  choose F hF hB hLip hLoc using hex
  refine ⟨F,hF,hB,hLoc,?_,?_⟩
  · intro x
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun p _=>hB p x))
  · intro x y
    calc
      _=|∑p,(F p x-F p y)|:=by rw [sum_sub_distrib]
      _≤∑p,|F p x-F p y|:=abs_sum_le_sum_abs _ _
      _≤∑p,weightedDistance (fun i=>if i∈S p then K p else 0) x y:=
        sum_le_sum (fun p _=>hLip p x y)
      _=∑i,(∑p,if i∈S p then K p else 0)*‖x i-y i‖:=by
        unfold weightedDistance
        rw [sum_comm]
        simp only [sum_mul]
      _≤weightedDistance L x y:=sum_le_sum (fun i _=>mul_le_mul_of_nonneg_right (hrow i) (norm_nonneg _))

end Differentiable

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
