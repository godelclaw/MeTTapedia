import Mettapedia.ProbabilityTheory.TranslationFrame
import Mettapedia.QuantumTheory.YangMills.SU2BoundaryResponse
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedLinearization
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedChain

/-!
# A uniform lower Gram bound for generated SU(2) plaquettes

The two outgoing edges of a face determine it. Translate both by
signed rotations. The mixed difference of an arbitrary linear
combination of plaquette traces isolates one coefficient, in four
ordered quaternion components. Conditional on the preceding field,
the dual tests are orthogonal. Integration over the preceding field
then gives the same estimate with the exact generated density.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open MeasureTheory Finset
open scoped Classical RealInnerProductSpace Quaternion

namespace Mettapedia.QuantumTheory.YangMills.WilsonPlaquetteGram

open SU2WilsonBlockPilot SU2WilsonCoordinates SU2WilsonBlockIntegration
open SU2WilsonAveragedBlock SU2WilsonAveragedKernel SU2WilsonAveragedPaths
open SU2BoundaryResponse StrongCouplingCrossing WilsonDyadicGeometry
open Mettapedia.ProbabilityTheory.TranslationFrame (dual probe)
open SU2WilsonAveragedLinearization (quaternion_inv_star)

variable {n : ℕ}

private lemma step_ne (i : Fin 4) : (step i : Site 4 n) ≠ 0 := by
  have : Fact (1 < n + 3) := ⟨by omega⟩
  intro h
  have hh := congrFun h i
  simp [step] at hh

/-- Two distinct outgoing links at the same site select a unique face. -/
theorem corner {p q : Plaquette 4 n}
    (h : linkAt p 0 ∈ support q) (h' : linkAt p 3 ∈ support q) : p = q := by
  obtain ⟨a,_,ha⟩ := mem_image.mp h
  obtain ⟨b,_,hb⟩ := mem_image.mp h'
  have hn : a ≠ b := by
    rintro rfl
    have := linkAt_injective p (ha.symm.trans hb)
    contradiction
  have hx : (linkAt q a).1 = (linkAt q b).1 := by rw [ha,hb]; rfl
  have hd : (linkAt q a).2 < (linkAt q b).2 := by rw [ha,hb]; exact p.2.2
  have he : (step q.2.1.1 : Site 4 n) ≠ step q.2.1.2 := by
    intro he
    have : Fact (1 < n+3) := ⟨by omega⟩
    simpa [step,q.2.2.ne] using congrFun he q.2.1.1
  have hf : a = 0 ∧ b = 3 := by
    fin_cases a <;> fin_cases b <;>
      simp [linkAt,step_ne,he,he.symm,q.2.2.not_gt] at hn hx hd ⊢
  obtain ⟨rfl,rfl⟩ := hf
  have h₁ := congrArg Prod.fst ha.symm
  have h₂ := congrArg Prod.snd ha.symm
  have h₃ := congrArg Prod.snd hb.symm
  exact Prod.ext h₁ (Subtype.ext (Prod.ext h₂ h₃))

structure Rotation where
  c : ℝ
  d : ℝ
  unit : c^2 + d^2 = 1

def sign (x : Bool) : ℝ := if x then 1 else -1

namespace Rotation

def quat (R : Rotation) (i : Fin 3) (x : Bool) : ℍ :=
  ![⟨R.c,sign x * R.d,0,0⟩,⟨R.c,0,sign x * R.d,0⟩,
    ⟨R.c,0,0,sign x * R.d⟩] i

lemma norm_quat (R : Rotation) (i : Fin 3) (x : Bool) : ‖R.quat i x‖ = 1 := by
  have he : Quaternion.normSq (R.quat i x) = 1 := by
    fin_cases i <;> cases x <;> norm_num [quat,Quaternion.normSq_def',sign] <;>
      linarith only [R.unit]
  rw [Quaternion.normSq_eq_norm_mul_self] at he
  nlinarith [norm_nonneg (R.quat i x)]

def turn (R : Rotation) (i : Fin 3) (x : Bool) : SU2 :=
  ⟨matrix (R.quat i x),matrix_mem _ (R.norm_quat i x)⟩

lemma turn_quat (R : Rotation) (i : Fin 3) (x : Bool) :
    quaternion (R.turn i x) = R.quat i x :=
  matrix_injective (matrix_quaternion _)

lemma sum_turn (R : Rotation) (i : Fin 3) (x : Bool) (U : SU2) :
    quaternion (R.turn i x * U) + quaternion ((R.turn i x)⁻¹ * U) =
      (2*R.c) • quaternion U := by
  rw [quaternion_mul,quaternion_mul,quaternion_inv_star,turn_quat,← add_mul]
  have hs : R.quat i x + star (R.quat i x) = (2 * R.c) • (1:ℍ) := by
    fin_cases i <;> apply Quaternion.ext <;> simp [quat] <;> ring
  rw [hs,smul_mul_assoc,one_mul]

end Rotation

def leftAxis : Fin 4 → Fin 3 := ![0,1,2,0]
def rightAxis : Fin 4 → Fin 3 := ![0,2,0,1]

def pure : Rotation := ⟨0,1,by norm_num⟩

def component (i : Fin 4) (P : SU2) : ℝ :=
  traceScore (pure.turn (leftAxis i) true * P * (pure.turn (rightAxis i) true)⁻¹)

lemma score_eq (P : SU2) : traceScore P = -(quaternion P).re := by
  rw [← scalar_eq_quaternion_re,Thermal.scalar,neg_neg]

lemma components (P : SU2) : ∑ i, component i P ^ 2 = 1 := by
  have h := normSq_quaternion P
  rw [Quaternion.normSq_def'] at h
  simp only [component,score_eq,quaternion_mul,quaternion_inv_star,Rotation.turn_quat]
  simp [Fin.sum_univ_succ,leftAxis,rightAxis,Rotation.quat,pure,sign,
    Quaternion.re_mul,Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul]
  linarith

lemma square_difference (R : Rotation) (i : Fin 4) (P : SU2) :
    ∑ x, ∑ y, sign x * sign y *
      traceScore (R.turn (leftAxis i) x * P * (R.turn (rightAxis i) y)⁻¹) =
        4 * R.d ^ 2 * component i P := by
  simp only [Fintype.sum_bool,component,score_eq,quaternion_mul,quaternion_inv_star,
    Rotation.turn_quat]
  fin_cases i <;> simp [leftAxis,rightAxis,Rotation.quat,pure,sign,
    Quaternion.re_mul,Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul] <;> ring


abbrev Channel := Fin 4 × Bool × Bool

def face (p : Plaquette 4 n) (U : Field n) : SU2 :=
  holonomy (fun i => U (linkAt p i))

def shift (R : Rotation) (p : Plaquette 4 n) (k : Channel) : Field n :=
  fun l => if l = linkAt p 0 then R.turn (leftAxis k.1) k.2.1 else
    if l = linkAt p 3 then R.turn (rightAxis k.1) k.2.2 else 1

def factor (p : Plaquette 4 n) (k : Channel) (U : Field n) : ℝ :=
  component k.1 (face p U) * (sign k.2.1 * sign k.2.2)

lemma continuous_factor (p : Plaquette 4 n) (k : Channel) : Continuous (factor p k) := by
  have hf : Continuous (face p) := by
    unfold face holonomy
    fun_prop
  have hc : Continuous (component k.1) := by
    have hm := (continuous_const (y := pure.turn (leftAxis k.1) true)).mul
      (continuous_id (X := SU2))
    have ht := continuous_traceScore.comp (hm.mul
      (continuous_const (y := (pure.turn (rightAxis k.1) true)⁻¹)))
    exact ht
  exact (hc.comp hf).mul continuous_const

lemma factor_bound (p : Plaquette 4 n) (k : Channel) (U : Field n) : |factor p k U| ≤ 1 := by
  have hs (x : Bool) : |sign x| = 1 := by cases x <;> norm_num [sign]
  simpa only [factor,abs_mul,hs,one_mul,mul_one] using
    (show |component k.1 (face p U)| ≤ 1 from abs_traceScore_le _)

lemma face_shift (R : Rotation) (p : Plaquette 4 n) (k : Channel) (U : Field n) :
    face p (shift R p k * U) =
      R.turn (leftAxis k.1) k.2.1 * face p U * (R.turn (rightAxis k.1) k.2.2)⁻¹ := by
  simp [face,holonomy,Pi.mul_apply,shift,(linkAt_injective p).eq_iff,mul_assoc]

lemma probe_trace (R : Rotation) (p : Plaquette 4 n) (U : Field n) :
    probe (shift R p) (factor p) (plaquetteTrace p) U = 4 * R.d ^ 2 := by
  have he (V : Field n) : plaquetteTrace p V = traceScore (face p V) := rfl
  simp only [probe,Fintype.sum_prod_type,factor,he,face_shift]
  rw [← mul_one (4 * R.d ^ 2),← components (face p U),mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [mul_assoc (component i (face p U)),← mul_sum (a := component i (face p U))]
  rw [square_difference]
  ring

open WilsonLocalResponse (DependsOn)

lemma probe_other (R : Rotation) {p q : Plaquette 4 n} (hpq : p ≠ q)
    {F : Field n → ℝ} (hf : DependsOn (support q) F) (U : Field n) :
    probe (shift R p) (factor p) F U = 0 := by
  simp only [probe,Fintype.sum_prod_type]
  refine sum_eq_zero fun i _ => ?_
  by_cases h : linkAt p 0 ∈ support q
  · have hn := fun h' => hpq (corner h h')
    refine sum_eq_zero fun x _ => ?_
    have he : F (shift R p (i,x,true) * U) = F (shift R p (i,x,false) * U) := by
      apply hf
      intro l hl
      simp [Pi.mul_apply,shift,ne_of_mem_of_not_mem hl hn]
    rw [Fintype.sum_bool,he]
    simp [factor,sign]
  · have he (y : Bool) :
        F (shift R p (i,true,y) * U) = F (shift R p (i,false,y) * U) := by
      apply hf
      intro l hl
      simp [Pi.mul_apply,shift,ne_of_mem_of_not_mem hl h]
    rw [Fintype.sum_bool,← sum_add_distrib]
    refine sum_eq_zero fun y _ => ?_
    rw [he]
    cases y <;> simp [factor,sign]

/-- The parameter of a row is fixed before sampling its SU(2) link. -/
def law (s : ℝ) (m : Link 4 n → ℍ) (U : Field n) : ℝ :=
  ∏ l, rho s (m l) (U l)

lemma law_pos (s : ℝ) (m : Link 4 n → ℍ) (U : Field n) : 0 < law s m U :=
  prod_pos fun _ _ => rho_pos _ _ _

lemma continuous_law (s : ℝ) (m : Link 4 n → ℍ) : Continuous (law s m) := by
  apply continuous_finsetProd
  intro l _
  have h : Continuous (fun U : Field n => ((s, m l), U l)) :=
    continuous_const.prodMk (continuous_apply l)
  have hr := continuous_rho.comp h
  exact hr

lemma ratio_local (R : Rotation) (p : Plaquette 4 n) (k : Channel)
    (s : ℝ) (m : Link 4 n → ℍ) :
    DependsOn (support p) (fun U => law s m ((shift R p k)⁻¹ * U) / law s m U) := by
  intro U V h
  simp only [law,← prod_div_distrib]
  refine prod_congr rfl fun l _ => ?_
  by_cases hl : l ∈ support p
  · rw [Pi.mul_apply,Pi.mul_apply,h l hl]
  · have hn (i : Fin 4) : l ≠ linkAt p i :=
      fun he => hl (mem_image.mpr ⟨i,mem_univ _,he.symm⟩)
    simp only [Pi.mul_apply,Pi.inv_apply,shift,ite_eq_right (hn _),inv_one,one_mul,
      div_self (rho_pos _ _ _).ne']

lemma dual_local (R : Rotation) (p : Plaquette 4 n) (s : ℝ) (m : Link 4 n → ℍ) :
    DependsOn (support p) (dual (law s m) (shift R p) (factor p)) := by
  intro U V h
  apply sum_congr rfl
  intro k _
  have he : face p ((shift R p k)⁻¹ * U) = face p ((shift R p k)⁻¹ * V) := by
    refine congrArg holonomy ?_
    funext i
    rw [Pi.mul_apply,Pi.mul_apply,h _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩)]
  have he' := ratio_local R p k s m U V h
  dsimp only at he'
  rw [mul_div_assoc,mul_div_assoc,he']
  simp only [factor,he]

/-- At concentration s choose a rotation with squared sine 1/(1+s). -/
def thermal (s : ℝ) (hs : 0 ≤ s) : Rotation where
  c := Real.sqrt (s/(1+s))
  d := Real.sqrt (1/(1+s))
  unit := by
    rw [Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    field_simp
    ring

lemma thermal_cost {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ 1 - (thermal s hs).c ∧ s * (1 - (thermal s hs).c) ≤ 1 := by
  have he := Real.sq_sqrt (show 0 ≤ s/(1+s) from by positivity)
  have hl : s/(1+s) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hc : Real.sqrt (s/(1+s)) ≤ 1 := by nlinarith
  have hu : 1 - Real.sqrt (s/(1+s)) ≤ 1/(1+s) := by
    have hh : s/(1+s) + 1/(1+s) = 1 := by field_simp; ring
    nlinarith [Real.sqrt_nonneg (s/(1+s))]
  exact ⟨sub_nonneg.mpr hc, (mul_le_mul_of_nonneg_left hu hs).trans
    (by simpa only [← mul_div_assoc,mul_one] using hl)⟩

lemma rho_mid {s : ℝ} (hs : 0 ≤ s) (i : Fin 3) (x : Bool)
    {m : ℍ} (hm : ‖m‖ ≤ 1) (U : SU2) :
    rho s m U ^ 2 ≤ Real.exp 2 * rho s m ((thermal s hs).turn i x * U) *
      rho s m (((thermal s hs).turn i x)⁻¹ * U) := by
  let R := thermal s hs
  have hp := (le_abs_self _).trans ((abs_pairing_le U m).trans hm)
  have he : pairing (R.turn i x * U) m + pairing ((R.turn i x)⁻¹ * U) m =
      (2*R.c) * pairing U m := by
    unfold pairing
    rw [← inner_add_left,R.sum_turn,real_inner_smul_left]
  have hc := (mul_le_mul_of_nonneg_left hp
    (mul_nonneg hs (thermal_cost hs).1)).trans_eq (mul_one _)
  have h := hc.trans (thermal_cost hs).2
  change _ ≤ Real.exp 2 * rho s m (R.turn i x * U) * rho s m ((R.turn i x)⁻¹ * U)
  unfold rho
  rw [div_pow,← mul_div_assoc (Real.exp 2),div_mul_div_comm,← pow_two (Z s m)]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  simp only [weight,ContinuousMap.coe_mk,← Real.exp_add,← Real.exp_nat_mul]
  push_cast
  apply Real.exp_le_exp.mpr
  unfold R at he ⊢
  linarith only [congrArg (fun u => s * u) he,h]

lemma law_mid {s : ℝ} (hs : 0 ≤ s)
    (m : Link 4 n → ℍ) (hm : ∀ l, ‖m l‖ ≤ 1) (p : Plaquette 4 n)
    (k : Channel) (U : Field n) :
    law s m U ^ 2 ≤ Real.exp 4 * law s m (shift (thermal s hs) p k * U) *
      law s m ((shift (thermal s hs) p k)⁻¹ * U) := by
  let t (i : Fin 4) (l : Link 4 n) := if l = linkAt p i then Real.exp 2 else 1
  have he (i) : ∏ l, t i l = Real.exp 2 := by simp [t]
  have hc : Real.exp 4 = ∏ l, t 0 l * t 3 l := by
    rw [prod_mul_distrib,he,he,← Real.exp_add]
    norm_num
  have hn : linkAt p 0 ≠ linkAt p 3 := (linkAt_injective p).ne (by decide)
  unfold law
  rw [hc,← prod_pow,← prod_mul_distrib,← prod_mul_distrib]
  refine prod_le_prod₀ (fun l _ => sq_nonneg _) fun l _ => ?_
  by_cases h : l = linkAt p 0
  · subst l
    simpa [t,hn,Pi.mul_apply,shift] using
      rho_mid hs (leftAxis k.1) k.2.1 (hm (linkAt p 0)) (U (linkAt p 0))
  by_cases h' : l = linkAt p 3
  · subst l
    simpa [t,hn.symm,Pi.mul_apply,shift] using
      rho_mid hs (rightAxis k.1) k.2.2 (hm (linkAt p 3)) (U (linkAt p 3))
  simp [t,h,h',Pi.mul_apply,shift,sq]

def reading (c : Plaquette 4 n → ℝ) (U : Field n) : ℝ :=
  ∑ p, c p * plaquetteTrace p U

lemma continuous_reading (c : Plaquette 4 n → ℝ) : Continuous (reading c) :=
  continuous_finsetSum _ fun p _ => continuous_const.mul (plaquetteTrace p).continuous

lemma recover (R : Rotation) (p : Plaquette 4 n) (c : Plaquette 4 n → ℝ) (a : ℝ)
    (U : Field n) :
    probe (shift R p) (factor p) (fun V => reading c V - a) U =
      c p * (4 * R.d ^ 2) := by
  have hc : probe (shift R p) (factor p) (fun _ => a) U = 0 := by
    simp only [probe,Fintype.sum_prod_type]
    refine sum_eq_zero fun i _ => sum_eq_zero fun x _ => ?_
    rw [Fintype.sum_bool]
    simp [factor,sign]
  have hs : probe (shift R p) (factor p) (reading c) U =
      ∑ q, c q * probe (shift R p) (factor p) (plaquetteTrace q) U := by
    simp only [probe,reading,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun q _ => sum_congr rfl fun k _ => mul_left_comm _ _ _
  rw [sum_eq_single p] at hs
  · simp only [probe,mul_sub,sum_sub_distrib]
    change probe (shift R p) (factor p) (reading c) U -
      probe (shift R p) (factor p) (fun _ => a) U = _
    rw [hs,hc,sub_zero,probe_trace]
  · intro q _ hq
    rw [probe_other R hq.symm (plaquetteTrace_local q),mul_zero]
  · simp

/-- Uniform in the link count and in all quaternion centers in the
unit ball. The scalar a is arbitrary, so may be the true mean. -/
theorem product_lower {s : ℝ} (hs : 0 ≤ s)
    (m : Link 4 n → ℍ) (hm : ∀ l, ‖m l‖ ≤ 1)
    (c : Plaquette 4 n → ℝ) (a : ℝ) :
    (∑ p, c p ^ 2) * (∫ U, law s m U) ≤
      16 * Real.exp 4 * (1+s)^2 * ∫ U, (reading c U - a)^2 * law s m U := by
  let R := thermal s hs
  have he := Mettapedia.ProbabilityTheory.TranslationFrame.estimate volume
    (continuous_law s m) (law_pos s m) (shift R) factor continuous_factor factor_bound
    (Real.exp_pos 4) (law_mid hs m hm)
    (fun p q h => probe_other R h (dual_local R q s m))
    (fun p => c p * (4 * R.d ^ 2)) ((continuous_reading c).sub (continuous_const (y := a)))
    (fun p => recover R p c a)
  have hc : Fintype.card Channel = 16 := by simp [Channel]
  have hd : R.d ^ 2 = 1/(1+s) := Real.sq_sqrt (by positivity)
  simp only [hd,hc,mul_pow,← sum_mul] at he
  push_cast at he
  have hh : 0 < 1+s := by positivity
  field_simp at he
  simp only [Pi.sub_apply] at he
  linarith only [he]

/-- The bound passes through the full integration without any restriction
on how the incoming positive weight was generated. -/
theorem generated_lower {s : ℝ} (hs : 0 ≤ s)
    (W : C(Field (doubleIndex n), ℝ)) (hW : ∀ U, 0 < W U)
    (c : Plaquette 4 n → ℝ) (a : ℝ) :
    (∑ p, c p ^ 2) * (∫ U, W U) ≤ 16 * Real.exp 4 * (1+s)^2 *
      ∫ V, (reading c V - a)^2 * coarseDensity n s W V := by
  let L : Field n × Field (doubleIndex n) → ℝ :=
    fun p => W p.2 * ((reading c p.1 - a)^2 * density n s p)
  have hc : Continuous L := (W.continuous.comp continuous_snd).mul
    (((((continuous_reading c).comp continuous_fst).sub continuous_const).pow 2).mul
      (density n s).continuous)
  have hi := hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    (μ := volume.prod volume)
  have he (V : Field n) :
      (reading c V - a)^2 * coarseDensity n s W V = ∫ U, L (V,U) := by
    change (reading c V - a)^2 * (∫ U, W U * density n s (V,U)) = _
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun U => mul_left_comm _ _ _)
  simp_rw [he]
  rw [integral_integral_swap hi,← integral_const_mul,← integral_const_mul]
  refine integral_mono ((W.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)).const_mul _) (hi.integral_prod_right.const_mul _) ?_
  intro U
  have hh := product_lower hs (mean U) (norm_mean_le U) c a
  change _ * (∫ V, density n s (V,U)) ≤
    _ * (∫ V, (reading c V - a)^2 * density n s (V,U)) at hh
  rw [integral_density,mul_one] at hh
  dsimp only [L]
  rw [integral_const_mul,mul_left_comm,mul_comm _ (W U)]
  exact mul_le_mul_of_nonneg_left hh (hW U).le

open WilsonBlockElimination

def linearTrace (c : Plaquette 4 n → ℝ) : C(Field n, ℝ) :=
  ⟨reading c, continuous_reading c⟩

/-- At every positive depth the Gram matrix of all plaquettes dominates
the identity times 1/(16 exp(4) (1+s)^2), in the actual marginal. -/
theorem chain_lower {s : ℝ} (hs : 0 ≤ s) (j : ℕ)
    (W : C(Field (scaleIndex n (j+1)), ℝ)) (hW : ∀ U, 0 < W U)
    (c : Plaquette 4 n → ℝ) :
    (∑ p, c p ^ 2) ≤ 16 * Real.exp 4 * (1+s)^2 *
      covariance volume (SU2WilsonAveragedChain.density n s (j+1) W)
        (linearTrace c) (linearTrace c) := by
  induction j with
  | succ j ih =>
    exact ih _ (coarseDensity_pos (scaleIndex n (j+1)) s W hW)
  | zero =>
    let Z := coarseDensity n s W
    have hz : ∀ V, 0 < Z V := coarseDensity_pos n s W hW
    change _ ≤ _ * covariance volume Z (linearTrace c) (linearTrace c)
    rw [← covariance_centered volume Z _ _ hz,covariance,expectation_centered volume Z _ hz,
      zero_mul,sub_zero]
    unfold expectation
    rw [← mul_div_assoc,le_div_iff₀ (partition_pos volume Z hz)]
    have he (V : Field n) :
        Z V * (centered volume Z (linearTrace c) * centered volume Z (linearTrace c)) V =
          (reading c V - expectation volume Z (linearTrace c))^2 * Z V := by
      rw [mul_comm,sq]
      simp [centered,linearTrace]
    simp_rw [he]
    rw [show (∫ V, Z V) = ∫ U, W U from partition_coarse n s W]
    exact generated_lower hs W hW c (expectation volume Z (linearTrace c))

end Mettapedia.QuantumTheory.YangMills.WilsonPlaquetteGram
