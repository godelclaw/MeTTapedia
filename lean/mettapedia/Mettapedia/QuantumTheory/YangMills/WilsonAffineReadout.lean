import Mettapedia.QuantumTheory.YangMills.WilsonGuardedExtraction
import Mettapedia.QuantumTheory.YangMills.WilsonGeneratedKinetic

/-!
# Reading a local kinetic tensor at a constant field

On a lifted patch remove the second rotation by a site gauge. What
remains is a straight line in the first angle with rotating colors.
Its slope at zero second angle is affine in position. The acceleration
pairs with a pure gauge and drops out. In particular a local residual
with its affine Hessian subtracted contributes exactly zero to the mixed
derivative of the log density.
-/

noncomputable section
set_option autoImplicit false
open scoped Quaternion ContDiff

namespace Mettapedia.QuantumTheory.YangMills.WilsonAffineReadout
open SU2WilsonBlockPilot SU2WilsonCoordinates SU2WilsonQuarticModes
open WilsonAffineExtraction WilsonCurvatureChart WilsonGaugeHessian
open WilsonGeneratedKinetic (mixed background)
open WilsonPhysicalConvexity
open MaxwellAffineGauge (axis)
open SU2WilsonAveragedHaarFrames (adjointEquiv expChart_adjointEquiv imaginary_adjointEquiv)
open SU2WilsonAveragedKernel (frame_apply)


section Calculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}

theorem second (hf : ContDiff ℝ 2 f) (z v : E) :
    deriv (deriv (fun x : ℝ => f (x • v + z))) 0 = fderiv ℝ (fderiv ℝ f) z v v := by
  have ha (x : ℝ) : HasDerivAt (fun t : ℝ => t • v + z) v x := by
    simpa using ((hasDerivAt_id' x).smul_const v).add_const z
  have hb : deriv (fun x : ℝ => f (x • v + z)) =
      (fun x : ℝ => fderiv ℝ f (x • v + z) v) := by
    funext x
    exact (((hf.differentiable (by decide)) _).hasFDerivAt.comp_hasDerivAt x (ha x)).deriv
  rw [hb]
  have hh := ((((hf.fderiv_right (m := 1) le_rfl).differentiable (by decide))
    _).hasFDerivAt.comp_hasDerivAt 0 (ha 0)).clm_apply (hasDerivAt_const (0:ℝ) v)
  simpa [Function.comp_def] using hh.deriv

theorem rotating (hf : ContDiff ℝ 2 f)
    {A : ℝ → E} (ha : ContDiff ℝ 2 A)
    (hz : fderiv ℝ (fderiv ℝ f) 0 (A 0) = 0) :
    mixed (fun x y => f (x • A y)) =
      2 * fderiv ℝ (fderiv ℝ f) 0 (deriv A 0) (deriv A 0) := by
  let B := fderiv ℝ (fderiv ℝ f) 0
  have hs : ∀ u v, B u v = B v u := hf.contDiffAt.isSymmSndFDerivAt (by simp)
  have he (y : ℝ) : deriv (deriv (fun x : ℝ => f (x • A y))) 0 = B (A y) (A y) := by
    simpa only [add_zero] using second hf 0 (A y)
  have hA (y : ℝ) := (ha.differentiable (by decide) y).hasDerivAt
  have hh : deriv (fun y => B (A y) (A y)) = fun y => 2 * B (A y) (deriv A y) := by
    funext y
    have h := ((B.hasFDerivAt.comp_hasDerivAt y (hA y)).clm_apply (hA y)).deriv
    simpa only [Function.comp_def,hs (deriv A y),two_mul] using h
  have hb := ((ContDiff.deriv' (n := 1) ha).differentiable (by decide) 0).hasDerivAt
  have hd := (((B.hasFDerivAt.comp_hasDerivAt 0 (hA 0)).clm_apply hb).const_mul 2).deriv
  unfold mixed
  simp_rw [he]
  rw [hh]
  simpa [Function.comp_def, B, hz] using hd

end Calculus

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def turn (y : ℝ) := expChart (colorAxis 1 y)

theorem turn_add (y z : ℝ) : turn (y+z) = turn y * turn z := by
  apply quaternion_injective
  simp only [turn,quaternion_mul,quaternion_axis1_all]
  apply Quaternion.ext <;> simp [Real.cos_add,Real.sin_add]
  all_goals ring

def spin (y : ℝ) := Real.cos (2*y) • colorAxis 2 1 - Real.sin (2*y) • colorAxis 0 1

theorem spin_eq (y : ℝ) : spin y = adjointEquiv (turn y) (colorAxis 2 1) := by
  have hi : Function.Injective imaginary := Function.LeftInverse.injective
    (show Function.LeftInverse vectorL imaginary from vectorL_imaginary)
  apply hi
  rw [imaginary_adjointEquiv,frame_apply,SU2WilsonAveragedLinearization.quaternion_inv_star,
    turn,quaternion_axis1_all,spin,Real.cos_two_mul',Real.sin_two_mul]
  have hI : imaginary (colorAxis 2 1) = (⟨0,1,0,0⟩ : ℍ) := by
    apply Quaternion.ext <;> simp [imaginary, colorAxis]
  have hK : imaginary (colorAxis 0 1) = (⟨0,0,0,1⟩ : ℍ) := by
    apply Quaternion.ext <;> simp [imaginary, colorAxis]
  rw [map_sub,map_smul,map_smul,hI,hK]
  apply Quaternion.ext <;> simp <;> ring

theorem spin_angle (x y : ℝ) :
    expChart (x • spin y) = turn y * expChart (colorAxis 2 x) * (turn y)⁻¹ := by
  have he : x • colorAxis 2 1 = colorAxis 2 x := by
    ext i; fin_cases i <;> simp [colorAxis]
  rw [spin_eq,← map_smul,he,expChart_adjointEquiv]


variable {α : Type*} (P : Patch α)

def test (x y : ℝ) (a : α) : SU2 :=
  if P.dir a = 0 then expChart (colorAxis 2 x) else
  if P.dir a = 1 then turn y else 1

def wave (t y : ℝ) (a : α) : Vector :=
  (P.weight t a)⁻¹ • (if P.dir a = 0 then spin (P.x a 1 * y) else 0)

def site (y : ℝ) (z : Point) := turn (z 1 * y)

theorem straighten {t : ℝ} (ht : 0 < t) (x y : ℝ) (a : α) :
    site y (P.x a) * test P x y a * (site y (P.endpt a))⁻¹ =
      angle (P.weight t) (x • wave P t y) a := by
  rw [angle,Pi.smul_apply,wave,smul_comm (P.weight t a),smul_inv_smul₀ (P.weight_pos ht a).ne']
  by_cases h : P.dir a = 0
  · simp [site,test,Patch.endpt,axis,h,spin_angle]
  by_cases h' : P.dir a = 1
  · simp [site,test,Patch.endpt,axis,h',add_mul,turn_add]
  · have hh : (1:Fin 4) ≠ P.dir a := Ne.symm h'
    simp [site,test,Patch.endpt,axis,h,h',hh]

variable [Fintype α]

theorem wave_smooth (t : ℝ) : ContDiff ℝ 2 (wave P t) := by
  apply contDiff_pi.mpr
  intro a
  unfold wave
  split_ifs
  · unfold spin; fun_prop
  · fun_prop

omit [Fintype α] in
theorem wave_zero (t : ℝ) :
    wave P t 0 = scaledGradient P.x P.endpt (P.weight t)
      (fun z => -(z 0:ℝ) • colorAxis 2 1) := by
  funext a
  unfold wave scaledGradient Patch.endpt
  congr 1
  by_cases h : P.dir a = 0
  · simp [h,axis,spin]
    module
  · simp [h,axis,Ne.symm h]

def plane : Forms := Pi.single ⟨(0,1),by decide⟩ (colorAxis 0 1)

theorem plane_value (x : Point) (j : Fin 4) :
    uniform plane x j = if j = 1 then (x 0:ℝ) • colorAxis 0 1 else 0 := by
  have he (i : Fin 4) : entry i j plane =
      if i = 0 ∧ j = 1 then colorAxis 0 1 else 0 := by
    unfold entry
    split
    · simp [plane,Pi.single_apply,Subtype.ext_iff]
    · rename_i h
      rw [zero_apply,ite_eq_right]
      rintro ⟨rfl,rfl⟩
      exact h (by decide)
  simp [uniform,potential,_root_.sum_apply,he,ite_and]

theorem wave_velocity (t : ℝ) :
    deriv (wave P t) 0 = (2:ℝ) • P.lift t plane +
      scaledGradient P.x P.endpt (P.weight t)
        (fun z => (2 * (z 0:ℝ) * z 1) • colorAxis 0 1) := by
  apply HasDerivAt.deriv
  apply hasDerivAt_pi.mpr
  intro a
  rw [Pi.add_apply,Pi.smul_apply,Patch.lift_apply,Patch.sample,plane_value,scaledGradient,
    Patch.endpt,smul_comm (2:ℝ) ((P.weight t a)⁻¹),← smul_add]
  unfold wave
  refine HasDerivAt.const_smul (f := fun y : ℝ =>
    if P.dir a = 0 then spin (P.x a 1 * y) else 0) ((P.weight t a)⁻¹) ?_
  by_cases h : P.dir a = 0
  · simp only [h,axis,Pi.add_apply,Pi.single_apply,Fin.reduceEq,ite_true,ite_false,Int.cast_add,
      Int.cast_one,add_zero,smul_zero,zero_add]
    let b := (P.x a 1:ℝ)
    have hd := ((hasDerivAt_id' (0:ℝ)).const_mul b).const_mul 2
    have hh := (hd.cos.smul_const (colorAxis 2 1)).sub (hd.sin.smul_const (colorAxis 0 1))
    simp only [mul_zero,mul_one,Real.sin_zero,neg_zero,Real.cos_zero,one_mul,zero_mul,zero_smul] at hh
    convert! hh using 1
    unfold b
    module
  · suffices (2:ℝ) • (if P.dir a = 1 then (P.x a 0:ℝ) • colorAxis 0 1 else 0) +
        ((2 * (P.x a 0:ℝ) * P.x a 1) • colorAxis 0 1 -
         (2 * ((P.x a + axis (P.dir a)) 0:ℝ) * (P.x a + axis (P.dir a)) 1) • colorAxis 0 1) = 0 by
      rw [this]
      simp only [h,ite_false]
      exact hasDerivAt_const _ _
    by_cases h' : P.dir a = 1
    · simp [h',axis]; module
    · simp [h',axis,Ne.symm h,Ne.symm h']


variable {G : (α → SU2) → ℝ} {t : ℝ}

/-- The factor eight is the square of the bracket normalization times
the second derivative of the square in the second angle. -/
theorem local_readout (ht : 0 < t) (h : Invariant P.x P.endpt G)
    (hf : ContDiff ℝ 2 (G ∘ angle (P.weight t))) :
    mixed (fun x y => G (test P x y)) = 8 * P.kinetic t G plane plane := by
  have he : (fun x y => G (test P x y)) =
      (fun x y => (G ∘ angle (P.weight t)) (x • wave P t y)) := by
    funext x y
    rw [← h (site y) (test P x y)]
    simp_rw [straighten P ht]
    rfl
  have hn := h.null (fun a => (P.weight_pos ht a).ne') hf
  let B := fderiv ℝ (fderiv ℝ (G ∘ angle (P.weight t))) 0
  have hs : ∀ u v, B u v = B v u := hf.contDiffAt.isSymmSndFDerivAt (by simp)
  have hz (v : α → Vector) (φ : Point → Vector) :
      B v (scaledGradient P.x P.endpt (P.weight t) φ) = 0 := by
    rw [hs,show B _ = 0 from hn φ]; rfl
  rw [he,rotating hf (wave_smooth P t) (by rw [wave_zero]; apply hn),wave_velocity]
  change 2 * B _ _ = 8 * B (P.lift t plane) (P.lift t plane)
  simp only [map_add,map_smul,add_apply,smul_apply,
    hz,smul_eq_mul,show ∀ φ, B (scaledGradient P.x P.endpt (P.weight t) φ) = 0 from hn,
    zero_apply]
  ring

theorem extracted (ht : 0 < t) (h : Invariant P.x P.endpt G)
    (hf : ContDiff ℝ 2 (G ∘ angle (P.weight t))) :
    mixed (fun x y => P.extracted t G (test P x y)) = 0 := by
  have hr : ContDiff ℝ 2 (P.extracted t G ∘ angle (P.weight t)) := by
    rw [P.residual_eq]
    exact (hf.sub contDiff_const).sub (Mettapedia.Analysis.QuadraticExtraction.smooth _
      ((P.chart_smooth t).of_le (by simp)))
  rw [local_readout P ht (P.invariant _ h hf) hr,P.projection ht hf]
  simp


section Winding

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}

/-- No gauge hypothesis. This test remains valid in a winding sector. -/
theorem fourth (hf : ContDiff ℝ 4 f) (v w : E) :
    mixed (fun x y : ℝ => f (x • v + y • w)) =
      iteratedFDeriv ℝ 4 f 0 ![w,w,v,v] := by
  let L : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ v).comp (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) v)
  have hc : ContDiff ℝ 2 (fderiv ℝ (fderiv ℝ f)) :=
    (hf.fderiv_right (m := 3) le_rfl).fderiv_right le_rfl
  have he := L.iteratedFDeriv_comp_left (x := 0) hc.contDiffAt
    (by simp : (2:ℕ∞ω) ≤ 2)
  have hv := congrArg (fun T : E [×2]→L[ℝ] ℝ => T ![w,w]) he
  rw [iteratedFDeriv_two_apply] at hv
  unfold mixed
  simp_rw [second (hf.of_le (by decide : (2:ℕ∞ω) ≤ 4))]
  rw [iteratedFDeriv_succ_apply_right,iteratedFDeriv_succ_apply_right]
  refine Eq.trans ?_ (Eq.trans hv ?_)
  · have hh := second (L.contDiff.comp hc) 0 w
    simp only [add_zero] at hh
    exact hh
  · rw [show Fin.init (Fin.init ![w,w,v,v]) = ![w,w] by funext i; fin_cases i <;> rfl]
    rfl

theorem fourth_bound (hf : ContDiff ℝ 4 f) (v w : E) {r : ℝ}
    (hv : ‖v‖ ≤ r) (hw : ‖w‖ ≤ r) :
    |mixed (fun x y : ℝ => f (x • v + y • w))| ≤ ‖iteratedFDeriv ℝ 4 f 0‖ * r^4 := by
  rw [fourth hf,← Real.norm_eq_abs]
  refine ((iteratedFDeriv ℝ 4 f 0).le_opNorm _).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hh (i : Fin 4) : ‖(![w,w,v,v] : Fin 4 → E) i‖ ≤ r := by
    fin_cases i <;> first | exact hv | exact hw
  simpa using Finset.prod_le_prod₀ (s := Finset.univ)
    (fun i _ => norm_nonneg ((![w,w,v,v] : Fin 4 → E) i)) (fun i _ => hh i)

end Winding

open WilsonGuardedExtraction (Budget Trial)
open StrongCouplingCrossing (Link Site)

def slope (t : ℝ) (i : Fin 4) (k : Fin 3) (a : α) : Vector :=
  (P.weight t a)⁻¹ • (if P.dir a = i then colorAxis k 1 else 0)

omit [Fintype α] in
theorem test_angle (ht : 0 < t) (x y : ℝ) :
    test P x y = angle (P.weight t) (x • slope P t 0 2 + y • slope P t 1 1) := by
  have he (z : ℝ) (k) : z • colorAxis k 1 = colorAxis k z := by
    ext j; simp [colorAxis,PiLp.single_apply]
  funext a
  rw [angle,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,smul_add,
    smul_comm (P.weight t a) x,smul_comm (P.weight t a) y,slope,slope,
    smul_inv_smul₀ (P.weight_pos ht a).ne',smul_inv_smul₀ (P.weight_pos ht a).ne']
  unfold test
  split_ifs <;> first | omega | simp only [he,smul_zero,add_zero,zero_add,expChart_zero,turn]

theorem slope_bound (ht : 0 < t) (i k) : ‖slope P t i k‖ ≤ t⁻¹ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun a => ?_
  have hw : t ≤ P.weight t a := by
    unfold Patch.weight
    exact le_mul_of_one_le_right ht.le (one_le_pow₀ (by simp))
  unfold slope
  split
  · rw [norm_smul,norm_colorAxis,abs_one,mul_one,Real.norm_eq_abs,abs_of_pos
      (inv_pos.mpr (P.weight_pos ht a))]
    exact (inv_le_inv₀ (P.weight_pos ht a) ht).mpr hw
  · simp [ht.le]

theorem test_smooth (ht : 0 < t) (hf : ContDiff ℝ 4 (G ∘ angle (P.weight t))) :
    ContDiff ℝ 4 (fun z : ℝ × ℝ => G (test P z.1 z.2)) := by
  simp_rw [test_angle P ht]
  exact hf.comp (f := fun z : ℝ × ℝ => z.1 • slope P t 0 2 + z.2 • slope P t 1 1) (by fun_prop)

theorem without_lift (ht : 0 < t) {C : ℝ} {D : Set (α → SU2)}
    (h1 : 1 ∈ D) (hc : Budget P t D G C)
    (hf : ContDiff ℝ 4 (G ∘ angle (P.weight t))) :
    |mixed (fun x y => G (test P x y))| ≤ C * t⁻¹ ^ 4 := by
  let T : Trial α := { Trial.origin P t with k := 4 }
  have ho := Trial.origin_admissible P ht h1
  have h := hc T ⟨ho.1,show 4 ≤ 5 by decide,ho.2.2⟩
  have he : T.chart = angle (P.weight t) := by
    funext x a
    simp [T,Trial.origin,Trial.chart,rotate,angle,letter]
  rw [Trial.cost,he] at h
  simp_rw [test_angle P ht]
  exact (fourth_bound hf _ _ (slope_bound P ht 0 2) (slope_bound P ht 1 1)).trans
    (mul_le_mul_of_nonneg_right h (by positivity))

open Filter Topology

theorem mixed_congr {f g : ℝ → ℝ → ℝ}
    (h : ∀ᶠ z : ℝ × ℝ in 𝓝 0, f z.1 z.2 = g z.1 z.2) : mixed f = mixed g := by
  rw [show (0:ℝ × ℝ) = (0,0) from rfl, nhds_prod_eq] at h
  obtain ⟨u,hu,v,hv,he⟩ := eventually_prod_iff.mp h
  have h2 : (fun y => deriv (deriv (fun x => f x y)) 0) =ᶠ[𝓝 0]
      (fun y => deriv (deriv (fun x => g x y)) 0) := by
    filter_upwards [hv] with y hy
    have h1 : (fun x => f x y) =ᶠ[𝓝 0] (fun x => g x y) := by
      filter_upwards [hu] with x hx using he hx hy
    exact h1.deriv.deriv_eq
  exact h2.deriv.deriv_eq

abbrev PairFn := ℝ × ℝ → ℝ

theorem pair_fourth (f : PairFn) (hf : ContDiff ℝ 4 f) :
    mixed (fun x y => f (x,y)) = iteratedFDeriv ℝ 4 f 0 ![(0,1),(0,1),(1,0),(1,0)] := by
  have he (x y : ℝ) : x • ((1,0) : ℝ × ℝ) + y • ((0,1) : ℝ × ℝ) = (x,y) := by
    ext <;> simp
  simpa only [he] using fourth hf (1,0) (0,1)

open Finset
variable {ι : Type*} [Fintype ι]

theorem pair_sum (f : PairFn) (H : ι → PairFn)
    (hf : ContDiff ℝ 4 f) (hH : ∀ i, ContDiff ℝ 4 (H i)) :
    mixed (fun x y => f (x,y) - ∑ i, H i (x,y)) =
      mixed (fun x y => f (x,y)) - ∑ i, mixed (fun x y => H i (x,y)) := by
  let s := fun z => ∑ i, H i z
  have hs : ContDiff ℝ 4 s := ContDiff.sum fun i _ => hH i
  change mixed (fun x y => (f - s) (x,y)) = _
  rw [pair_fourth (f - s) (hf.sub hs),iteratedFDeriv_sub_apply hf.contDiffAt hs.contDiffAt,
    pair_fourth f hf]
  have he : iteratedFDeriv ℝ 4 s = ∑ i, iteratedFDeriv ℝ 4 (H i) :=
    iteratedFDeriv_sum (fun i _ => hH i)
  simp_rw [fun i => pair_fourth _ (hH i)]
  rw [he,Finset.sum_apply,sub_apply,_root_.sum_apply]



open WilsonGeneratedKinetic (coefficient)
open WilsonGuardedExtraction (Config)
variable {n : ℕ}

theorem per_site (o : ι → Site 4 n) (w C : ι → ℝ) {R : ℝ}
    (hc : ∀ z J, (∀ i ∈ J, o i = z) → ∑ i ∈ J, w i * C i ≤ R) :
    ∑ i, w i * C i ≤ (n + 3 : ℝ)^4 * R := by
  classical
  rw [← Finset.sum_fiberwise (s := univ) o (fun i => w i * C i)]
  refine (sum_le_sum (g := fun _ => R)
    (fun z _ => hc z _ fun _ hi => (mem_filter.mp hi).2)).trans_eq ?_
  simp [StrongCouplingCrossing.Site,ZMod.card]

def predicted (n : ℕ) (f : PairFn) (short : ι → Bool) (o : ι → Site 4 n)
    (t : ℝ) (H : ι → Config (Link 4 n) → ℝ) :=
  (-mixed (fun x y => f (x,y)) + ∑ i,
    if short i then 8 * (torus (o i)).kinetic t (H i) plane plane else 0) /
      (8*(n+3:ℝ)^4)

/-- The regular expression for the log density only has to be exact
near the probe origin. Local terms enter through their extracted
tensors, and the loss on every other term is paid against its weight.
All normalizing constants are allowed in the regular expression. -/
theorem readout (W : C(Config (Link 4 n),ℝ)) (f : PairFn)
    (short : ι → Bool) (o : ι → Site 4 n) (H : ι → Config (Link 4 n) → ℝ)
    (D : ι → Set (Config (Link 4 n))) (w C : ι → ℝ) {R d : ℝ}
    (ht : 0 < t) (h1 : ∀ i, 1 ∈ D i)
    (hf : ContDiff ℝ 4 f)
    (hh : ∀ i, ContDiff ℝ 4 (H i ∘ angle ((torus (o i)).weight t)))
    (hg : ∀ i, short i = true →
      Invariant (torus (o i)).x (torus (o i)).endpt (H i))
    (hb : ∀ i, Budget (torus (o i)) t (D i) (H i) (C i))
    (hw : ∀ i, 0 ≤ w i)
    (hl : ∀ i, short i = false → Real.exp d ≤ w i)
    (hc : ∀ z J, (∀ i ∈ J, o i = z) → ∑ i ∈ J, w i * C i ≤ R)
    (he : ∀ᶠ z : ℝ × ℝ in 𝓝 0,
      Real.log (W (background n z.1 z.2)) = f z - ∑ i, H i (background n z.1 z.2)) :
    |coefficient n W - predicted n f short o t H| ≤ R * Real.exp (-d) / (8*t^4) := by
  let A (i : ι) (z : ℝ × ℝ) := H i (background n z.1 z.2)
  let m (i : ι) := mixed (fun x y => A i (x,y))
  let p (i : ι) := if short i then 8 * (torus (o i)).kinetic t (H i) plane plane else 0
  have ha (i : ι) : ContDiff ℝ 4 (A i) := test_smooth (torus (o i)) ht (hh i)
  have hc' (i : ι) := (norm_nonneg _).trans ((hb i).value (h1 i))
  have hi (i : ι) : |m i - p i| ≤ w i * C i * (Real.exp (-d) * t⁻¹ ^ 4) := by
    by_cases h : short i = true
    · have h0 : m i = p i := by
        unfold p
        rw [ite_eq_left h]
        exact local_readout (torus (o i)) ht (hg i h) ((hh i).of_le (by decide))
      rw [h0,sub_self,abs_zero]
      exact mul_nonneg (mul_nonneg (hw _) (hc' _)) (by positivity)
    · rw [show p i = 0 by simp [p,h],sub_zero]
      refine (without_lift (torus (o i)) ht (h1 i) (hb i) (hh i)).trans ?_
      calc
        _ = Real.exp d * C i * (Real.exp (-d) * t⁻¹ ^ 4) := by
          rw [Real.exp_neg]; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hl i (by simpa using h)) (hc' i)) (by positivity)
  have hs : |∑ i, (m i - p i)| ≤
      ((n+3:ℝ)^4 * R) * (Real.exp (-d) * t⁻¹ ^ 4) := by
    refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (fun i _ => hi i)).trans ?_)
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (per_site o w C hc) (by positivity)
  have he' : coefficient n W - predicted n f short o t H =
      (∑ i, (m i - p i)) / (8*(n+3:ℝ)^4) := by
    unfold coefficient predicted
    have hu := mixed_congr (f := fun x y => Real.log (W (background n x y)))
      (g := fun x y => f (x,y) - ∑ i, A i (x,y)) he
    rw [hu,pair_sum _ _ hf ha,sum_sub_distrib]
    unfold m p
    ring
  rw [he',abs_div,abs_of_pos (by positivity : 0 < 8*(n+3:ℝ)^4)]
  exact (div_le_div_of_nonneg_right hs (by positivity)).trans_eq (by field_simp)


open Mettapedia.Combinatorics.PolymerGas (coverSize)
open Mettapedia.Combinatorics.PolymerGas.CoverBox (Torus box weight diameter mem_box)
open WilsonDyadicGeometry (gaugeAct scaleIndex)
open WilsonLocalResponse (DependsOn)
open SU2WilsonAveragedBlock (wilsonDensity)
open SU2WilsonAveragedLaplace (historyMeasure)
open WilsonGeneratedKinetic (joint firstMark secondMark wilson)
open WilsonBlockElimination (covariance)
open scoped Classical

abbrev Grid (n : ℕ) := Torus (fun _ : Fin 4 => n+3)

def fits (r : ℕ) (X : Finset (Grid n)) : Bool :=
  decide (4*r*coverSize (box r) X + 2 < n+3)

theorem fits_radius {r : ℕ} (hr : 0 < r) {o : Grid n} {l : Link 4 n}
    {X : Finset (Grid n)} (hx : o ∈ X) (hl : l.1 ∈ X) (hh : fits r X = true) :
    2 * radius (pos o l) + 2 < n+3 := by
  let k := coverSize (box r) X
  have he : 4*r*k + 2 < n+3 := of_decide_eq_true hh
  have ha : 2 * (2*r*k) + 2 < n+3 := by
    rwa [show 2 * (2*r*k) = 4*r*k by ring]
  obtain ⟨z,hz,hv⟩ := mem_box.mp (diameter hr hx hl)
  have hc : radius (pos o l) ≤ 2*r*k := by
    refine Finset.sup_le fun i _ => ?_
    have hb : |z i| ≤ (↑(2*r*k) : ℤ) := hz i
    have hh : pos o l i = z i := by
      apply (ZMod.valMinAbs_spec _ (z i)).mpr
      constructor
      · change l.1 i - o i = _
        rw [hv]
        abel
      · rw [Set.mem_Ioc]
        have := abs_le.mp hb
        omega
    rw [hh]
    exact_mod_cast (show (↑(z i).natAbs:ℤ) ≤ ↑(2*r*k) by simpa using hb)
  omega

theorem covered (W : C(Config (Link 4 n),ℝ)) (f : PairFn)
    (o : ι → Grid n) (X : ι → Finset (Grid n)) (S : ι → Finset (Link 4 n))
    (H : ι → Config (Link 4 n) → ℝ) (D : ι → Set (Config (Link 4 n)))
    (C : ι → ℝ) {R a : ℝ} {r : ℕ} (hr : 0 < r) (ha : 0 ≤ a) (ht : 0 < t)
    (h1 : ∀ i, 1 ∈ D i) (hx : ∀ i, o i ∈ X i) (hs : ∀ i l, l ∈ S i → l.1 ∈ X i)
    (hf : ContDiff ℝ 4 f)
    (hh : ∀ i, ContDiff ℝ 4 (H i ∘ angle ((torus (o i)).weight t)))
    (hl : ∀ i, DependsOn (S i) (H i))
    (hg : ∀ i g U, H i (gaugeAct g U) = H i U)
    (hb : ∀ i, Budget (torus (o i)) t (D i) (H i) (C i))
    (hc : ∀ z J, (∀ i ∈ J, o i = z) → ∑ i ∈ J, weight r a (X i) * C i ≤ R)
    (he : ∀ᶠ z : ℝ × ℝ in 𝓝 0,
      Real.log (W (background n z.1 z.2)) = f z - ∑ i, H i (background n z.1 z.2)) :
    |coefficient n W
        - predicted n f (fun i => fits r (X i)) o t H| ≤
      R * Real.exp (-(a * ((n:ℝ)+1) / (4*r))) / (8*t^4) := by
  refine readout _ _ _ _ _ D (fun i => weight r a (X i)) C ht h1 hf hh ?_ hb
    (fun _ => (Real.exp_pos _).le) ?_ hc he
  · intro i hi
    exact lift_invariant (o i) (hl i) (fun l h => fits_radius hr (hx i) (hs i l h) hi) (hg i)
  · intro i hi
    let k := coverSize (box r) (X i)
    have hh : ¬ 4*r*k + 2 < n+3 := of_decide_eq_false hi
    have hm : (n:ℝ)+1 ≤ 4*r*k := by
      exact_mod_cast (show n+1 ≤ 4*r*k by omega)
    rw [weight,Real.exp_le_exp,div_le_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left hm ha).trans_eq (by unfold k; ring)

/-- Exponential error on the actual two-axis history covariance.
The assumptions concern the local decomposition of the log likelihood
at the observed scale. The period is n+3, the number of eliminations
is j+1 and the kernel parameter stays 4β at every elimination. -/
theorem wilson_readout (j : ℕ) (β : ℝ) (f : PairFn)
    (o : ι → Grid n) (X : ι → Finset (Grid n)) (S : ι → Finset (Link 4 n))
    (H : ι → Config (Link 4 n) → ℝ) (D : ι → Set (Config (Link 4 n)))
    (C : ι → ℝ) {R a : ℝ} {r : ℕ} (hr : 0 < r) (ha : 0 ≤ a) (ht : 0 < t)
    (h1 : ∀ i, 1 ∈ D i) (hx : ∀ i, o i ∈ X i) (hs : ∀ i l, l ∈ S i → l.1 ∈ X i)
    (hf : ContDiff ℝ 4 f)
    (hh : ∀ i, ContDiff ℝ 4 (H i ∘ angle ((torus (o i)).weight t)))
    (hl : ∀ i, DependsOn (S i) (H i))
    (hg : ∀ i g U, H i (gaugeAct g U) = H i U)
    (hb : ∀ i, Budget (torus (o i)) t (D i) (H i) (C i))
    (hc : ∀ z J, (∀ i ∈ J, o i = z) → ∑ i ∈ J, weight r a (X i) * C i ≤ R)
    (he : ∀ᶠ z : ℝ × ℝ in 𝓝 0,
      Real.log (SU2WilsonAveragedChain.density n (4*β) (j+1) (wilsonDensity (scaleIndex n j) β)
        (background n z.1 z.2)) = f z - ∑ i, H i (background n z.1 z.2)) :
    |-covariance (historyMeasure n j) (joint n j (4*β) (wilsonDensity (scaleIndex n j) β))
          (firstMark n j (4*β)) (secondMark n j (4*β)) / (8 * (n + 3 : ℝ)^4)
        - predicted n f (fun i => fits r (X i)) o t H| ≤
      R * Real.exp (-(a * ((n:ℝ)+1) / (4*r))) / (8*t^4) := by
  rw [← wilson]
  exact covered _ f o X S H D C hr ha ht h1 hx hs hf hh hl hg hb hc he

end Mettapedia.QuantumTheory.YangMills.WilsonAffineReadout
