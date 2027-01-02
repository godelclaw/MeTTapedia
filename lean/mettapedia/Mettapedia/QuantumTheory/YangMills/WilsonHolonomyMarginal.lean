import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedLimit
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedFiniteEnergy
import Mettapedia.QuantumTheory.YangMills.WilsonCollectiveResponse

/-!
# Pinning a middle plaquette in the averaged Wilson measure

Left multiplication on one link changes the holonomy by exactly
the same factor. Integrating this action of the Haar group gives the
density of a plaquette without a choice of gauge or a chart. The
normalizer of each link kernel remains inside the fine integral.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Finset MeasureTheory Real
open scoped Classical Quaternion
namespace Mettapedia.QuantumTheory.YangMills.WilsonHolonomyMarginal

open StrongCouplingCrossing (Link Site Plaquette linkAt linkAt_injective holonomy)
open SU2WilsonBlockPilot WilsonDyadicGeometry
open CompactTransferGap
open SU2WilsonAveragedBlock SU2WilsonAveragedKernel SU2WilsonAveragedPaths
open SU2WilsonAveragedClassical SU2WilsonAveragedFiniteEnergy
open SU2WilsonBlockIntegration SU2WilsonCoordinates
open WilsonCollectiveResponse (peaks generatedCost generatedCost_lower coupled_pos)

variable {n : ℕ}

def loop (p : Plaquette 4 n) (V : Field n) : SU2 :=
  holonomy fun i => V (linkAt p i)

@[fun_prop] lemma continuous_loop (p : Plaquette 4 n) : Continuous (loop p) := by
  unfold loop holonomy
  fun_prop

def single (p : Plaquette 4 n) (g : SU2) : Field n :=
  fun l => if l = linkAt p 0 then g else 1

@[fun_prop] lemma continuous_single (p : Plaquette 4 n) : Continuous (single p) := by
  apply continuous_pi
  intro l
  unfold single
  split_ifs <;> fun_prop

lemma single_loop (p : Plaquette 4 n) (g : SU2) (V : Field n) :
    loop p (single p g * V) = g * loop p V := by
  have hi (i : Fin 4) : linkAt p i = linkAt p 0 ↔ i = 0 := (linkAt_injective p).eq_iff
  simp [loop,holonomy,single,hi,mul_assoc]

def pin (p : Plaquette 4 n) (g : SU2) (V : Field n) :=
  single p (g * (loop p V)⁻¹) * V

@[fun_prop] lemma continuous_pin (p : Plaquette 4 n) :
    Continuous (fun q : SU2 × Field n => pin p q.1 q.2) := by
  unfold pin
  fun_prop

@[simp] theorem loop_pin (p : Plaquette 4 n) (g : SU2) (V : Field n) :
    loop p (pin p g V) = g := by rw [pin,single_loop,inv_mul_cancel_right]

@[simp] lemma pin_self (p : Plaquette 4 n) (V : Field n) :
    pin p (loop p V) V = V := by
  ext l
  simp [pin,single]

theorem haar_pin (p : Plaquette 4 n) (f : C(Field n,ℝ)) :
    (∫ g, ∫ V, f (pin p g V)) = ∫ V, f V := by
  have hi : Continuous (fun q : SU2 × Field n => f (pin p q.1 q.2)) :=
    f.continuous.comp (continuous_pin p)
  have hj : Continuous (fun q : Field n × SU2 => f (single p q.2 * q.1)) := by fun_prop
  rw [integral_integral_swap (hi.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  calc
    _ = ∫ V, ∫ g, f (single p g * V) := by
      apply integral_congr_ae
      filter_upwards with V
      exact integral_mul_right_eq_self (fun g : SU2 => f (single p g * V)) (loop p V)⁻¹
    _ = ∫ V, f V := by
      rw [integral_integral_swap (hj.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
      simp_rw [integral_mul_left_eq_self (fun V => f V)]
      simp

open WilsonBlockElimination (partition_pos normalizedLaw integral_normalizedLaw
  isProbabilityMeasure_normalizedLaw expectation)

/-- Density of a plaquette under an arbitrary continuous weight, before
division by the partition function. It uses the whole weight even when
the latter already contains other marked plaquettes. -/
def marginal (W : C(Field n,ℝ)) (p : Plaquette 4 n) : C(SU2,ℝ) where
  toFun g := ∫ V, W (pin p g V)
  continuous_toFun := by
    have hc := continuous_parametric_integral_of_continuous (μ := (volume : Measure (Field n)))
      (f := fun g V => W (pin p g V)) (W.continuous.comp (continuous_pin p))
      (s := Set.univ) isCompact_univ
    simpa only [Measure.restrict_univ] using hc

lemma continuous_pin_fixed (p : Plaquette 4 n) (g : SU2) : Continuous (pin p g) :=
  by unfold pin; fun_prop

theorem marginal_pos (W : C(Field n,ℝ)) (hW : ∀ V, 0 < W V)
    (p : Plaquette 4 n) (g : SU2) : 0 < marginal W p g :=
  partition_pos volume ⟨_,W.continuous.comp (continuous_pin_fixed p g)⟩
    (fun V => hW (pin p g V))

theorem integral_marginal (W : C(Field n,ℝ)) (p : Plaquette 4 n) :
    (∫ g, marginal W p g) = ∫ V, W V := haar_pin p W

theorem integral_marginal_mul (W : C(Field n,ℝ)) (p : Plaquette 4 n) (f : C(SU2,ℝ)) :
    (∫ V, W V * f (loop p V)) = ∫ g, marginal W p g * f g := by
  let F : C(Field n,ℝ) := ⟨fun V => W V * f (loop p V),by fun_prop⟩
  have he := haar_pin p F
  simp only [F,ContinuousMap.coe_mk,loop_pin,integral_mul_const] at he
  exact he.symm

theorem map_loop (W : C(Field n,ℝ)) (hW : ∀ V, 0 < W V) (p : Plaquette 4 n) :
    (normalizedLaw volume W).map (loop p) = normalizedLaw volume (marginal W p) := by
  let _ := isProbabilityMeasure_normalizedLaw volume _ hW
  let _ := isProbabilityMeasure_normalizedLaw volume _ (marginal_pos W hW p)
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro F
  rw [integral_map_of_stronglyMeasurable (continuous_loop p).measurable
    F.continuous.stronglyMeasurable]
  let f : C(SU2,ℝ) := ⟨F,F.continuous⟩
  let h : C(Field n,ℝ) := ⟨fun V => f (loop p V),by fun_prop⟩
  change (∫ V, h V ∂normalizedLaw volume W) = ∫ g, f g ∂normalizedLaw volume (marginal W p)
  rw [integral_normalizedLaw volume W hW, integral_normalizedLaw volume _ (marginal_pos W hW p),
    expectation, expectation, integral_marginal]
  exact congrArg (· / ∫ V, W V) (integral_marginal_mul W p f)

/-- First application, before division by the Wilson partition function. -/
def mass (β : ℝ) (p : Plaquette 4 n) := marginal (coupledDensity n 4 β) p

theorem mass_pos (β : ℝ) (p : Plaquette 4 n) (g : SU2) : 0 < mass β p g :=
  marginal_pos _ (coupled_pos β) p g

theorem integral_mass (β : ℝ) (p : Plaquette 4 n) :
    (∫ g, mass β p g) = ∫ U, wilsonDensity n β U :=
  (integral_marginal _ p).trans (partition_coarse _ _ _)

theorem integral_loop (β : ℝ) (p : Plaquette 4 n) (f : C(SU2,ℝ)) :
    (∫ V, coupledDensity n 4 β V * f (loop p V)) = ∫ g, mass β p g * f g :=
  integral_marginal_mul _ p f

/-- The probability law of the observed middle holonomy, including the
fine prior and the actual normalized kernel. -/
theorem law_loop (β : ℝ) (p : Plaquette 4 n) :
    (coarseLaw n (4*β) (wilsonDensity n β)).map (loop p) = normalizedLaw volume (mass β p) :=
  map_loop _ (coupled_pos β) p

lemma pin_gauge (p : Plaquette 4 n) (g : SU2) (V : Field n) (a : Site 4 n → SU2) :
    pin p (a p.1 * g * (a p.1)⁻¹) (gaugeAct a V) = gaugeAct a (pin p g V) := by
  have he : loop p (gaugeAct a V) = a p.1 * loop p V * (a p.1)⁻¹ :=
    WilsonDyadicGeometry.holonomy_gaugeAct a V p
  funext l
  simp only [pin,he,Pi.mul_apply,single,WilsonDyadicGeometry.gaugeAct]
  split
  · subst l
    simp only [linkAt,Matrix.cons_val_zero]
    group
  · simp

theorem marginal_conjugate (W : C(Field n,ℝ))
    (hW : ∀ (A : Site 4 n → SU2) V, W (gaugeAct A V) = W V)
    (p : Plaquette 4 n) (a g : SU2) : marginal W p (a*g*a⁻¹) = marginal W p g := by
  let A : Site 4 n → SU2 := fun _ => a
  have hm := SU2WilsonAveragedGauge.measurePreserving_gaugeAct A
  have he := integral_map_of_stronglyMeasurable (μ := (volume : Measure (Field n)))
    hm.measurable (W.continuous.comp
      (continuous_pin_fixed p (a*g*a⁻¹))).stronglyMeasurable
  rw [hm.map_eq] at he
  refine he.trans ?_
  apply integral_congr_ae
  filter_upwards with V
  change W (pin p (A p.1*g*(A p.1)⁻¹) (gaugeAct A V)) =
    W (pin p g V)
  rw [pin_gauge]
  exact hW A _

theorem mass_conjugate (β : ℝ) (p : Plaquette 4 n) (g a : SU2) :
    mass β p (a*g*a⁻¹) = mass β p g :=
  marginal_conjugate _ (SU2WilsonAveragedGauge.coarseDensity_gauge n (4*β) _
    (SU2WilsonAssembly.ScaleTwo.fineDensity_gauge n β)) p a g

lemma loop_chord (p : Plaquette 4 n) (V W : Field n) :
    ‖quaternion (loop p V) - quaternion (loop p W)‖ ≤ fieldChordDistance V W := by
  refine (norm_holonomy_difference_le (fun i => V (linkAt p i)) (fun i => W (linkAt p i))).trans ?_
  change ∑ i, fieldChord V W (linkAt p i) ≤ ∑ e, fieldChord V W e
  rw [← sum_image (f := fieldChord V W) (linkAt_injective p).injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun e _ _ => fieldChord_nonneg _ _ _)

lemma pin_chord (p : Plaquette 4 n) (g h : SU2) (V W : Field n) :
    fieldChordDistance (pin p g V) (pin p h W) ≤
      ‖quaternion g - quaternion h‖ + 2 * fieldChordDistance V W := by
  let L := single p (g * (loop p V)⁻¹)
  let R := single p (h * (loop p W)⁻¹)
  have he : fieldChordDistance L R =
      ‖quaternion (g*(loop p V)⁻¹) - quaternion (h*(loop p W)⁻¹)‖ := by
    unfold fieldChordDistance
    rw [sum_eq_single (linkAt p 0)]
    · simp [fieldChord,L,R,single]
    · intro l _ hl
      simp [fieldChord,L,R,single,hl]
    · simp
  have hn := norm_quaternion_mul_difference_le g (loop p V)⁻¹ h (loop p W)⁻¹
  rw [norm_quaternion_inv_difference,← he] at hn
  calc
    _ ≤ ∑ e, (fieldChord L R e + fieldChord V W e) := by
      exact sum_le_sum (fun e _ => norm_quaternion_mul_difference_le (L e) (V e) (R e) (W e))
    _ = fieldChordDistance L R + fieldChordDistance V W := sum_add_distrib
    _ ≤ _ := by linarith only [hn,loop_chord p V W]

/-- Passing a pointwise log cost through an integral. -/
lemma log_integral_le {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasureSpace X] [BorelSpace X] [SecondCountableTopology X]
    [IsProbabilityMeasure (volume : Measure X)] {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hf' : ∀ x, 0 < f x) (hg' : ∀ x, 0 < g x)
    {c : ℝ} (h : ∀ x, log (f x) - log (g x) ≤ c) :
    log (∫ x, f x) - log (∫ x, g x) ≤ c := by
  have hu : (∫ x, f x) ≤ Real.exp c * ∫ x, g x := by
    rw [← integral_const_mul]
    refine integral_mono (IntegralKernel.integrable_continuous_fun volume hf)
      (IntegralKernel.integrable_continuous_fun volume (continuous_const.mul hg)) ?_
    intro x
    rw [← log_le_log_iff (hf' x) (mul_pos (Real.exp_pos _) (hg' x)),log_mul
      (Real.exp_pos _).ne' (hg' x).ne',Real.log_exp]
    exact sub_le_iff_le_add.mp (h x)
  have hi : 0 < ∫ x, f x := partition_pos volume ⟨f,hf⟩ hf'
  have hj : 0 < ∫ x, g x := partition_pos volume ⟨g,hg⟩ hg'
  rw [← log_le_log_iff hi (mul_pos (Real.exp_pos _) hj),
    log_mul (Real.exp_pos _).ne' hj.ne',Real.log_exp] at hu
  exact sub_le_iff_le_add.mpr hu

lemma log_coupled_le {β : ℝ} (hβ : 0 ≤ β) (V W : Field n) :
    log (coupledDensity n 4 β V) - log (coupledDensity n 4 β W) ≤
      4*β * fieldChordDistance V W := by
  let f (V : Field n) (U : Field (doubleIndex n)) := wilsonDensity n β U * density n (4*β) (V,U)
  have hc (V : Field n) : Continuous (f V) := by unfold f; fun_prop
  have hp (V : Field n) (U : Field (doubleIndex n)) : 0 < f V U :=
    mul_pos (wilsonDensity_pos _ _ _) (density_pos _ _ _)
  refine log_integral_le (hc V) (hc W) (hp V) (hp W) ?_
  intro U
  have hl := log_density_difference_le (show 0 ≤ 4*β by positivity) V W U U
  rw [fieldChordDistance_self,mul_zero,zero_add] at hl
  simp only [f,Real.log_mul (wilsonDensity_pos _ _ _).ne' (density_pos _ _ _).ne',
    add_sub_add_left_eq_sub]
  exact (le_abs_self _).trans hl

theorem log_mass_le {β : ℝ} (hβ : 0 ≤ β) (p : Plaquette 4 n) (g h : SU2) :
    log (mass β p g) - log (mass β p h) ≤ 4*β*‖quaternion g - quaternion h‖ := by
  have hc (g : SU2) : Continuous (fun V => coupledDensity n 4 β (pin p g V)) :=
    (coupledDensity n 4 β).continuous.comp (continuous_pin_fixed p g)
  refine log_integral_le (hc g) (hc h) (fun _ => coupled_pos _ _) (fun _ => coupled_pos _ _) ?_
  intro V
  have hx := pin_chord p g h V V
  rw [fieldChordDistance_self,mul_zero,add_zero] at hx
  exact (log_coupled_le hβ _ _).trans (mul_le_mul_of_nonneg_left hx (by positivity))

/-- The probability normalization cancels in this log ratio. -/
def action (β : ℝ) (p : Plaquette 4 n) (g : SU2) :=
  log (mass β p 1) - log (mass β p g)

theorem action_abs {β : ℝ} (hβ : 0 ≤ β) (p : Plaquette 4 n) (g : SU2) :
    |action β p g| ≤ 4*β*‖quaternion g - 1‖ := by
  have h := log_mass_le hβ p 1 g
  rw [quaternion_one,norm_sub_rev] at h
  have k := log_mass_le hβ p g 1
  rw [quaternion_one] at k
  exact abs_le.mpr ⟨neg_le.mp (by simpa [action] using k),h⟩

/-- A normalized Haar test density at concentration b². -/
def testWeight (b : ℝ) (V U : Field n) :=
  ∏ e, rho (b^2) (quaternion (V e)) (U e)

lemma testWeight_continuous (b : ℝ) (V : Field n) : Continuous (testWeight b V) := by
  apply continuous_finsetProd
  intro i _
  have hc : Continuous (fun U : Field n => ((b^2,quaternion (V i)),U i)) :=
    continuous_const.prodMk (continuous_apply i)
  have h := continuous_rho.comp hc
  exact h

lemma testWeight_pos (b : ℝ) (V U : Field n) : 0 < testWeight b V U :=
  prod_pos fun _ _ => rho_pos _ _ _

lemma integral_testWeight (b : ℝ) (V : Field n) : (∫ U, testWeight b V U) = 1 := by
  unfold testWeight
  rw [volume_pi, integral_fintype_prod_eq_prod (μ := fun _ : Link 4 n => (volume : Measure SU2))]
  simp only [integral_rho, prod_const_one]

lemma log_test_one (b : ℝ) (u v : SU2) :
    log (rho (b^2) (quaternion v) u) + b*‖quaternion u-quaternion v‖ ≤
      kernelCorrection (b^2) + 1/2 := by
  rw [rho,log_div (weight_pos _ _ _).ne' (Z_pos _ _).ne',Z_eq_radial,norm_quaternion,one_smul]
  change log (Real.exp (b^2 * pairing u (quaternion v))) - _ + _ ≤ _
  rw [Real.log_exp,kernelCorrection,pairing]
  have h := sq_nonneg (b*‖quaternion u-quaternion v‖ - 1)
  rw [sub_sq,mul_pow,norm_sub_sq_real,norm_quaternion,norm_quaternion] at h
  linarith only [h]

def price (n : ℕ) (b : ℝ) :=
  (Fintype.card (Link 4 n) : ℝ) * (kernelCorrection (b^2) + 1/2)

theorem log_test (b : ℝ) (V U : Field n) :
    log (testWeight b V U) + b*fieldChordDistance U V ≤ price n b := by
  unfold testWeight price fieldChordDistance fieldChord
  rw [log_prod (fun _ _ => (rho_pos _ _ _).ne'),mul_sum,← sum_add_distrib]
  simpa only [sum_const,card_univ,nsmul_eq_mul] using
    sum_le_sum (s := univ) (fun i _ => log_test_one b (U i) (V i))

/-- The volume price for evaluating a log density at a specified
field is logarithmic in its link sensitivity. -/
theorem evaluation (V : Field n) (b : ℝ) {f : Field n → ℝ}
    (hf : Continuous f) (hp : ∀ U, 0 < f U)
    (hl : ∀ U, log (f V) - log (f U) ≤ b * fieldChordDistance U V) :
    log (f V) - log (∫ U, f U) ≤ price n b := by
  have hh := log_integral_le (testWeight_continuous b V) hf (testWeight_pos b V) hp
    (c := price n b - log (f V)) (fun U => by linarith only [log_test b V U,hl U])
  rw [integral_testWeight,log_one] at hh
  linarith only [hh]

theorem price_le (n : ℕ) {b : ℝ} (hb : 1 ≤ b) :
    price n b ≤ (Fintype.card (Link 4 n) : ℝ) * (5/2 + 16 * log b) := by
  have hh := kernelCorrection_le_log (show 1 ≤ b^2 by nlinarith)
  rw [Real.log_pow] at hh
  push_cast at hh
  exact mul_le_mul_of_nonneg_left (by linarith only [hh]) (by positivity)

lemma chord_symm (V W : Field n) : fieldChordDistance V W = fieldChordDistance W V := by
  apply sum_congr rfl
  intro l _
  exact norm_sub_rev _ _

def finePrice (n : ℕ) (β : ℝ) :=
  price (doubleIndex n) (71*β) + (Fintype.card (Link 4 n):ℝ)*kernelCorrection (4*β)

theorem generatedCost_upper {β : ℝ} (hβ : 0 ≤ β) (V : Field n) (U : Field (doubleIndex n)) :
    generatedCost n β V ≤ β * classicalAction 4 V U + finePrice n β := by
  let f (W : Field (doubleIndex n)) := wilsonDensity n β W * density n (4*β) (V,W)
  have hc : Continuous f := by unfold f; fun_prop
  have hp (W : Field (doubleIndex n)) : 0 < f W :=
    mul_pos (wilsonDensity_pos _ _ _) (density_pos _ _ _)
  have he := evaluation U (71*β) hc hp (by
    intro W
    have hh := log_density_difference_le (show 0 ≤ 4*β by positivity) V V U W
    rw [fieldChordDistance_self,mul_zero,add_zero] at hh
    have hs := mul_le_mul_of_nonneg_left (abs_le.mp (totalAction_difference_le U W)).1 hβ
    have hw (X : Field (doubleIndex n)) : log (wilsonDensity n β X) =
        -β*SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) X :=
      SU2WilsonAssembly.ScaleTwo.log_fineDensity_totalAction _ _ _
    simp only [f,Real.log_mul (wilsonDensity_pos _ _ _).ne' (density_pos _ _ _).ne',hw]
    rw [chord_symm W U]
    linarith only [hs,(abs_le.mp hh).2])
  have hj := jointCost_le_classicalAction_add hβ (by norm_num : (0:ℝ) ≤ 4) V U
  rw [jointCost_eq_log_density] at hj
  change -log (f U) + peaks n β ≤ _ at hj
  change peaks n β - log (∫ W, f W) ≤ _
  unfold finePrice
  linarith only [he,hj]

def errorBudget (n : ℕ) (β : ℝ) := finePrice n β + price n (8*β)

theorem cost_upper {β : ℝ} (hβ : 0 ≤ β) (p : Plaquette 4 n)
    (V : Field n) (U : Field (doubleIndex n)) :
    peaks n β - log (mass β p (loop p V)) ≤
      β * classicalAction 4 V U + errorBudget n β := by
  let f (W : Field n) := coupledDensity n 4 β (pin p (loop p V) W)
  have hc : Continuous f := by unfold f pin; fun_prop
  have he := evaluation V (8*β) hc (fun _ => coupled_pos _ _) (by
    intro W
    refine (log_coupled_le hβ _ _).trans ?_
    have hl := pin_chord p (loop p V) (loop p V) V W
    rw [sub_self,norm_zero,zero_add,chord_symm V W] at hl
    linarith only [mul_le_mul_of_nonneg_left hl hβ])
  change log (coupledDensity n 4 β (pin p (loop p V) V)) - log (mass β p (loop p V)) ≤ _ at he
  rw [pin_self] at he
  have hu := generatedCost_upper hβ V U
  change peaks n β - log (coupledDensity n 4 β V) ≤ _ at hu
  unfold errorBudget
  linarith only [he,hu]

theorem cost_lower {β L : ℝ} (hβ : 0 ≤ β) (p : Plaquette 4 n) (g : SU2)
    (hl : ∀ (V : Field n) (U : Field (doubleIndex n)), loop p V = g → L ≤ classicalAction 4 V U) :
    β*L ≤ peaks n β - log (mass β p g) := by
  have hc : Continuous (fun V => coupledDensity n 4 β (pin p g V)) := by unfold pin; fun_prop
  have he : mass β p g ≤ Real.exp (peaks n β - β*L) := by
    refine (integral_mono (IntegralKernel.integrable_continuous_fun volume hc)
      (integrable_const (Real.exp (peaks n β - β*L))) ?_).trans ?_
    case refine_2 => simp
    intro V
    have hu := generatedCost_lower hβ (pin p g V) (L := β*L) (fun U =>
      mul_le_mul_of_nonneg_left (hl _ U (loop_pin ..)) hβ)
    rw [← log_le_log_iff (coupled_pos _ _) (Real.exp_pos _),Real.log_exp]
    change β*L ≤ peaks n β - log (coupledDensity n 4 β (pin p g V)) at hu
    linarith only [hu]
  rw [← log_le_log_iff (mass_pos β p g) (Real.exp_pos _),Real.log_exp] at he
  linarith only [he]

lemma exists_minimum (p : Plaquette 4 n) (g : SU2) :
    ∃ c : ℝ, (∃ (V : Field n) (U : Field (doubleIndex n)),
      loop p V = g ∧ classicalAction 4 V U = c) ∧
      ∀ (V : Field n) (U : Field (doubleIndex n)), loop p V = g → c ≤ classicalAction 4 V U := by
  let f (z : Field n × Field (doubleIndex n)) := classicalAction 4 (pin p g z.1) z.2
  have hp := (continuous_pin_fixed p g).comp (continuous_fst (Y := Field (doubleIndex n)))
  have hs := continuous_softPenalty.comp (hp.prodMk continuous_snd)
  have ht := (SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n)).continuous.comp
    (continuous_snd (X := Field n))
  have hc : Continuous f := ht.add (hs.const_mul 4)
  obtain ⟨z,_,hz⟩ := isCompact_univ.exists_isMinOn
    (show (Set.univ : Set (Field n × Field (doubleIndex n))).Nonempty from ⟨(1,1),Set.mem_univ _⟩)
    hc.continuousOn
  refine ⟨f z,⟨_,_,loop_pin p g z.1,rfl⟩,?_⟩
  intro V U he
  have h : f z ≤ f (V,U) := hz (Set.mem_univ (V,U))
  simpa only [f,← he,pin_self] using h

/-- Minimum over the complete noncommuting fine field and all middle
links with prescribed holonomy. It does not involve the temperature. -/
def minimum (p : Plaquette 4 n) (g : SU2) := Classical.choose (exists_minimum p g)

theorem minimum_attained (p : Plaquette 4 n) (g : SU2) :
    ∃ (V : Field n) (U : Field (doubleIndex n)), loop p V = g ∧
      classicalAction 4 V U = minimum p g :=
  (Classical.choose_spec (exists_minimum p g)).1

theorem minimum_le (p : Plaquette 4 n) (g : SU2) (V : Field n)
    (U : Field (doubleIndex n)) (h : loop p V = g) : minimum p g ≤ classicalAction 4 V U :=
  (Classical.choose_spec (exists_minimum p g)).2 V U h

theorem minimum_nonneg (p : Plaquette 4 n) (g : SU2) : 0 ≤ minimum p g := by
  obtain ⟨V,U,_,he⟩ := minimum_attained p g
  rw [← he]
  exact (SU2WilsonAssembly.ScaleTwo.totalAction_nonneg _ _).trans
    (action_le_classicalAction (by norm_num) _ _)

@[simp] theorem minimum_one (p : Plaquette 4 n) : minimum p 1 = 0 := by
  refine le_antisymm ?_ (minimum_nonneg ..)
  have he := minimum_le p 1 1 1 (by simp [loop,holonomy])
  simpa only [classicalAction,SU2WilsonAveragedLimit.softPenalty_one,
    SU2WilsonAveragedLimit.action_one,mul_zero,add_zero] using he

theorem pinned_interval {β : ℝ} (hβ : 0 ≤ β) (p : Plaquette 4 n) (g : SU2) :
    peaks n β - log (mass β p g) - β*minimum p g ∈ Set.Icc (0:ℝ) (errorBudget n β) := by
  obtain ⟨V,U,hg,he⟩ := minimum_attained p g
  have hu := cost_upper hβ p V U
  rw [hg,he] at hu
  exact ⟨sub_nonneg.mpr (cost_lower hβ p g (minimum_le p g)), by linarith only [hu]⟩

/-- Uniform in the face and the holonomy, including the antipode.
The two pinning errors lie in the same one-sided interval. -/
theorem comparison {β : ℝ} (hβ : 0 ≤ β) (p : Plaquette 4 n) (g : SU2) :
    |action β p g - β*minimum p g| ≤ errorBudget n β := by
  obtain ⟨a,b⟩ := pinned_interval hβ p 1
  obtain ⟨c,d⟩ := pinned_interval hβ p g
  rw [minimum_one] at a b
  unfold action
  rw [abs_le]
  constructor <;> linarith only [a,b,c,d]

lemma link_count (n : ℕ) :
    (Fintype.card (Link 4 n):ℝ) = 4*((n:ℝ)+3)^4 := by
  simp only [Link,Site,Fintype.card_prod,Fintype.card_fun,ZMod.card,Fintype.card_fin]
  push_cast
  ring

/-- Finite-size error in units of log density. The side length is
that of the fine torus. -/
theorem errorBudget_le (n : ℕ) {β : ℝ} (hβ : 1 ≤ β) :
    errorBudget n β ≤ (89/8 + 70*log (71*β)) * ((doubleIndex n:ℝ)+3)^4 := by
  have ha := price_le (doubleIndex n) (show 1 ≤ 71*β by linarith)
  have hc := price_le n (show 1 ≤ 8*β by linarith)
  have hk := kernelCorrection_le_log (show 1 ≤ 4*β by linarith)
  have h₁ := Real.log_le_log (show 0 < 8*β by linarith) (show 8*β ≤ 71*β by linarith)
  have h₂ := Real.log_le_log (show 0 < 4*β by linarith) (show 4*β ≤ 71*β by linarith)
  have hh := add_le_add (add_le_add ha
    (mul_le_mul_of_nonneg_left (hk.trans
      (add_le_add_right (mul_le_mul_of_nonneg_left h₂ (by norm_num)) _))
      (Nat.cast_nonneg (α := ℝ) (Fintype.card (Link 4 n)))))
    (hc.trans (mul_le_mul_of_nonneg_left
      (add_le_add_right (mul_le_mul_of_nonneg_left h₁ (by norm_num)) _) (by positivity)))
  refine hh.trans_eq ?_
  rw [link_count,link_count]
  simp only [doubleIndex]
  push_cast
  ring

lemma log_window {r β a : ℝ} (ha : 0 < a) (ha' : a ≤ 128) (hr : 1 ≤ r) (hβ : r^18 ≤ β) :
    log (a*β) ≤ 18*r*(β/r^18) := by
  have hr' : 0 < r := by linarith
  have hβ' : 0 < β := lt_of_lt_of_le (by positivity) hβ
  have h₁ : 1 ≤ β/r^18 := (one_le_div (by positivity)).mpr hβ
  have h₂ := Real.log_le_sub_one_of_pos (show 0 < β/r^18 by positivity)
  have h₃ : log a ≤ 7 := by
    have h := Real.log_le_log ha (show a ≤ 2^7 by norm_num; exact ha')
    rw [Real.log_pow] at h
    push_cast at h
    linarith only [h,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  rw [Real.log_div hβ'.ne' (by positivity),Real.log_pow] at h₂
  rw [Real.log_mul ha.ne' hβ'.ne']
  push_cast at h₂
  nlinarith only [h₁,h₂,h₃,Real.log_le_sub_one_of_pos hr',
    mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr h₁)]

/-- Growing tori. One can take r to be the fourth root of the fine
side, so the hypotheses hold for all β at least side^(9/2).
No upper cutoff on β is needed for this comparison. -/
theorem comparison_window {r β : ℝ} (hr : 1 ≤ r)
    (hn : (doubleIndex n:ℝ)+3 ≤ r^4) (hβ : r^18 ≤ β) (p : Plaquette 4 n) (g : SU2) :
    |action β p g / β - minimum p g| ≤ 1280/r := by
  have hr' : 0 < r := by linarith
  have h₁ : 1 ≤ β := (one_le_pow₀ hr).trans hβ
  have hp : 0 < β := by linarith
  rw [div_sub' hp.ne', abs_div, abs_of_pos hp, div_le_iff₀ hp]
  refine (comparison hp.le p g).trans ((errorBudget_le n h₁).trans ?_)
  have hv : 1 ≤ β/r^18 := (one_le_div (by positivity)).mpr hβ
  have hu : 1 ≤ r * (β/r^18) := one_le_mul_of_one_le_of_one_le hr hv
  calc
    _ ≤ 1280*r*(β/r^18) * (r^4)^4 := mul_le_mul
      (by linarith only [hu,log_window (a := 71) (by norm_num) (by norm_num) hr hβ]) (pow_le_pow_left₀ (by positivity) hn _)
      (by positivity) (by positivity)
    _ = _ := by field_simp

open SU2WilsonAveragedJets (polar quaternion_polar)
open SU2WilsonAveragedLinearization (quaternion_inv_star)

set_option backward.isDefEq.respectTransparency false in
/-- An explicit intertwiner keeps the orientation of a noncentral
holonomy. If the first choice vanishes, use an imaginary direction. -/
theorem conjugate_of_real_part (g h : SU2) (he : (quaternion g).re = (quaternion h).re) :
    ∃ a : SU2, g = a*h*a⁻¹ := by
  by_cases hh : g = h
  · exact ⟨1,by simp [hh]⟩
  have hn : ∃ u : ℍ, quaternion g * u - u * quaternion h⁻¹ ≠ 0 := by
    by_contra! h0
    have hc : quaternion g = quaternion h⁻¹ := by simpa using sub_eq_zero.mp (h0 1)
    have h₁ := sub_eq_zero.mp (h0 ⟨0,1,0,0⟩)
    have h₂ := sub_eq_zero.mp (h0 ⟨0,0,1,0⟩)
    rw [← hc] at h₁ h₂
    have hi := congrArg (fun z : ℍ => z.imK) h₂
    have hj := congrArg (fun z : ℍ => z.imK) h₁
    have hk := congrArg (fun z : ℍ => z.imJ) h₁
    simp at hi hj hk
    apply hh
    apply quaternion_injective
    have hs := hc
    rw [quaternion_inv_star] at hs
    apply Quaternion.ext
    · exact he
    · have h := congrArg (fun z : ℍ => z.imI) hs
      simp at h
      linarith
    · have h := congrArg (fun z : ℍ => z.imJ) hs
      simp at h
      linarith
    · have h := congrArg (fun z : ℍ => z.imK) hs
      simp at h
      linarith
  obtain ⟨u,hu⟩ := hn
  let q := quaternion g * u - u * quaternion h⁻¹
  have hs : (quaternion g + quaternion g⁻¹)*u = u*(quaternion h + quaternion h⁻¹) := by
    rw [quaternion_inv_star,quaternion_inv_star,Quaternion.self_add_star',
      Quaternion.self_add_star',he]
    exact Quaternion.coe_commutes _ _
  have hx : quaternion g * q = q * quaternion h := by
    have hg : quaternion g * quaternion g⁻¹ = 1 := by rw [← quaternion_mul,mul_inv_cancel,quaternion_one]
    have hh' : quaternion h⁻¹ * quaternion h = 1 := by rw [← quaternion_mul,inv_mul_cancel,quaternion_one]
    unfold q
    have hq := congrArg (quaternion g * ·) hs
    simp only [add_mul,mul_add,← mul_assoc,hg,one_mul] at hq
    rw [mul_sub,sub_mul,mul_assoc u,hh',mul_one,← mul_assoc]
    exact sub_eq_sub_iff_add_eq_add.mpr (by rw [hq,← mul_assoc])
  refine ⟨polar q,?_⟩
  symm
  rw [mul_inv_eq_iff_eq_mul]
  symm
  apply quaternion_injective
  rw [quaternion_mul,quaternion_mul,quaternion_polar hu,mul_smul_comm,smul_mul_assoc,hx]

section Reflection
open scoped InnerProductSpace
open CompactTransferGap.IntegralKernel (integrable_continuous_fun)

/-- The normalized kernel on a pinned field differs in one exponential.
No lower bound on the center length is needed. -/
theorem density_pin (p : Plaquette 4 n) (s : ℝ) (g : SU2) (V : Field n)
    (U : Field (doubleIndex n)) :
    let l := linkAt p 0
    let a := quaternion (pin p 1 V l)
    density n s (pin p g V,U) = density n s (pin p 1 V,U) *
       Real.exp (s * ⟪(quaternion g - 1) * a,mean U l⟫_ℝ) := by
  intro l a
  have h0 : pin p g V l = g * pin p 1 V l := by simp [pin,l,single,mul_assoc]
  have h1 (j) (hj : j ≠ l) : pin p g V j = pin p 1 V j := by
    simp [pin,single,hj,l] at *
  have he : s * pairing (pin p g V l) (mean U l) =
      s * pairing (pin p 1 V l) (mean U l) +
        s * ⟪(quaternion g - 1) * a,mean U l⟫_ℝ := by
    rw [h0,pairing,pairing,quaternion_mul,sub_mul,one_mul,inner_sub_left]
    dsimp only [a]
    ring
  have hr : rho s (mean U l) (pin p g V l) =
      rho s (mean U l) (pin p 1 V l) * Real.exp (s * ⟪(quaternion g - 1) * a,mean U l⟫_ℝ) := by
    simp only [rho,weight,ContinuousMap.coe_mk,he,exp_add]
    ring
  have hp : (∏ j ∈ univ.erase l, rho s (mean U j) (pin p g V j)) =
      ∏ j ∈ univ.erase l, rho s (mean U j) (pin p 1 V j) := by
    apply prod_congr rfl
    intro j hj
    rw [h1 j (mem_erase.mp hj).1]
  simp only [SU2WilsonAveragedBlock.density,ContinuousMap.coe_mk,← mul_prod_erase _ _ (mem_univ l)]
  rw [hr,hp]
  ring

theorem opposite_pins (p : Plaquette 4 n) {s : ℝ} (hs : 0 ≤ s)
    (g : SU2) (V : Field n) (U : Field (doubleIndex n)) :
    Real.exp (-(s * potential g)) * (2 * density n s (pin p 1 V,U)) ≤
      density n s (pin p g V,U) + density n s (pin p g⁻¹ V,U) := by
  let l := linkAt p 0
  let a := quaternion (pin p 1 V l)
  let r (h : SU2) := s * ⟪(quaternion h - 1) * a,mean U l⟫_ℝ
  have he : quaternion g - 1 + (quaternion g⁻¹ - 1) =
      (-2*potential g) • (1:ℍ) := by
    rw [quaternion_inv_star,Thermal.potential_eq,scalar_eq_quaternion_re]
    ext <;> simp
    ring
  have hh : -(s*potential g) ≤ (r g + r g⁻¹)/2 := by
    unfold r
    rw [← mul_add,← inner_add_left,← add_mul,he,smul_mul_assoc,one_mul,real_inner_smul_left]
    have hb : ⟪a,mean U l⟫_ℝ ≤ 1 :=
      (le_abs_self _).trans ((abs_pairing_le _ _).trans (norm_mean_le U l))
    linarith only [mul_nonneg (mul_nonneg hs (potential_bounds g).1) (sub_nonneg.mpr hb)]
  rw [density_pin p s g,density_pin p s g⁻¹]
  change _ ≤ density n s (pin p 1 V,U) * Real.exp (r g) + density n s (pin p 1 V,U) * Real.exp (r g⁻¹)
  have he' : Real.exp (-(s*potential g)) * 2 ≤ Real.exp (r g) + Real.exp (r g⁻¹) := by
    have hu := sq_nonneg (Real.exp (r g/2) - Real.exp (r g⁻¹/2))
    rw [sub_sq, sq, sq, ← exp_add, ← exp_add, mul_assoc 2, ← exp_add,
      add_halves,add_halves,← add_div] at hu
    linarith only [hu,exp_le_exp.mpr hh]
  rw [← mul_assoc,← mul_add,mul_comm _ (density n s (pin p 1 V,U))]
  exact mul_le_mul_of_nonneg_left he' (density_pos n s (pin p 1 V,U)).le

/-- Each positive, gauge-invariant prior gives the same one-face envelope.
In particular it holds after tilting an earlier law with any subset of marks. -/
theorem pin_upper (p : Plaquette 4 n) {s : ℝ} (hs : 0 ≤ s)
    (W : C(Field (doubleIndex n),ℝ)) (hW : ∀ U, 0 < W U)
    (hG : ∀ (A : Site 4 (doubleIndex n) → SU2) U, W (gaugeAct A U) = W U) (g : SU2) :
    let m := marginal (coarseDensity n s W) p
    log (m 1) - log (m g) ≤ s * potential g := by
  intro m
  let r := Real.exp (-(s * potential g))
  let D := coarseDensity n s W
  have h1 : m g⁻¹ = m g := by
    obtain ⟨a,ha⟩ := conjugate_of_real_part g⁻¹ g (by rw [quaternion_inv_star]; simp)
    rw [ha]
    exact marginal_conjugate _ (SU2WilsonAveragedGauge.coarseDensity_gauge _ _ _ hG) p _ _
  have hp := marginal_pos D (coarseDensity_pos n s W hW) p
  have hV (V : Field n) :
      r * (2 * D (pin p 1 V)) ≤ D (pin p g V) + D (pin p g⁻¹ V) := by
    let F (a : SU2) (U : Field (doubleIndex n)) := W U * density n s (pin p a V,U)
    have hi a := integrable_continuous_fun volume (by unfold F; fun_prop : Continuous (F a))
    change r * (2 * ∫ U, F 1 U) ≤ (∫ U, F g U) + ∫ U, F g⁻¹ U
    rw [← integral_const_mul,← integral_const_mul,← integral_add (hi g) (hi g⁻¹)]
    refine integral_mono (((hi 1).const_mul 2).const_mul r) ((hi g).add (hi g⁻¹)) ?_
    intro U
    dsimp only [F]
    rw [← mul_add,mul_left_comm 2 (W U),mul_left_comm r (W U)]
    exact mul_le_mul_of_nonneg_left (opposite_pins p hs g V U) (hW U).le
  have h : r * (2 * m 1) ≤ m g + m g⁻¹ := by
    have hi a : Integrable (fun V => D (pin p a V)) volume :=
      integrable_continuous_fun volume (D.continuous.comp (continuous_pin_fixed p a))
    change r * (2 * ∫ V, D (pin p 1 V)) ≤ (∫ V, D (pin p g V)) + ∫ V, D (pin p g⁻¹ V)
    rw [← integral_const_mul,← integral_const_mul,← integral_add (hi g) (hi g⁻¹)]
    exact integral_mono (((hi 1).const_mul 2).const_mul r) ((hi g).add (hi g⁻¹)) hV
  rw [h1] at h
  have hm := Real.log_le_log (mul_pos (exp_pos _) (hp 1))
    (show Real.exp (-(s*potential g)) * m 1 ≤ m g by change r * m 1 ≤ m g; linarith)
  rw [log_mul (exp_pos _).ne' (hp 1).ne',log_exp] at hm
  change -(s*potential g) + log (m 1) ≤ log (m g) at hm
  linarith

end Reflection

theorem action_eq (β : ℝ) (p : Plaquette 4 n) (g h : SU2)
    (he : potential g = potential h) : action β p g = action β p h := by
  simp only [Thermal.potential_eq,scalar_eq_quaternion_re,sub_right_inj] at he
  obtain ⟨a,rfl⟩ := conjugate_of_real_part g h he
  rw [action,action,mass_conjugate]

def axialPoint (v : ℝ) : ℍ := ⟨v,√(1-v^2),0,0⟩

@[fun_prop] lemma continuous_axialPoint : Continuous axialPoint := by
  let i : ℍ := ⟨0,1,0,0⟩
  have hh : axialPoint = fun v : ℝ => v • (1:ℍ) + √(1-v^2) • i := by
    funext v
    ext <;> simp [axialPoint] <;> simp [i]
  rw [hh]
  fun_prop

def representative (y : ℝ) : SU2 :=
  let v := min 1 (max (-1) (1-y))
  sphereHomeomorph.symm ⟨axialPoint v,by
    rw [Metric.mem_sphere,dist_eq_norm,sub_zero]
    have hv : |v| ≤ 1 := abs_le.mpr ⟨le_min (by norm_num) (le_max_left ..),min_le_left ..⟩
    have hu : 0 ≤ 1-v^2 := by nlinarith only [sq_abs v,hv,abs_nonneg v]
    have hh : Quaternion.normSq (axialPoint v) = 1 := by
      rw [Quaternion.normSq_def']
      dsimp only [axialPoint]
      nlinarith only [Real.sq_sqrt hu]
    rw [Quaternion.normSq_eq_norm_mul_self] at hh
    nlinarith only [hh,norm_nonneg (axialPoint v)]⟩

@[fun_prop] lemma continuous_representative : Continuous representative := by
  apply sphereHomeomorph.symm.continuous.comp
  apply Continuous.subtype_mk
  fun_prop

theorem potential_representative {y : ℝ} (hy : y ∈ Set.Icc (0:ℝ) 2) :
    potential (representative y) = y := by
  rw [Thermal.potential_eq,scalar_eq_quaternion_re]
  change 1 - (sphereHomeomorph (representative y)).val.re = y
  unfold representative
  dsimp only
  rw [sphereHomeomorph.apply_symm_apply]
  change 1 - min 1 (max (-1:ℝ) (1-y)) = _
  rw [max_eq_right (by linarith only [hy.2]), min_eq_right (by linarith only [hy.1])]
  ring

/-- The energy coordinate starts at zero. Only its right germ enters
the Taylor polynomial, independently of the continuous extension. -/
def logProfile (W : C(Field n,ℝ)) (hW : ∀ V, 0 < W V) (β : ℝ)
    (p : Plaquette 4 n) : C(ℝ,ℝ) where
  toFun x := log (marginal W p 1) - log (marginal W p (representative (x/β)))
  continuous_toFun := by
    apply continuous_const.sub
    exact ((marginal W p).continuous.comp (continuous_representative.comp
      (continuous_id.div_const β))).log (fun _ => (marginal_pos W hW p _).ne')

theorem logProfile_loop (W : C(Field n,ℝ)) (hW : ∀ V, 0 < W V)
    (hG : ∀ (A : Site 4 n → SU2) V, W (gaugeAct A V) = W V)
    {β : ℝ} (hβ : β ≠ 0) (p : Plaquette 4 n) (V : Field n) :
    logProfile W hW β p (β*SU2WilsonAssembly.ScaleTwo.plaquetteAction p V) =
      log (marginal W p 1) - log (marginal W p (loop p V)) := by
  rw [SU2WilsonAssembly.ScaleTwo.plaquetteAction_apply]
  have he := potential_representative (potential_bounds (loop p V))
  simp only [Thermal.potential_eq,scalar_eq_quaternion_re,sub_right_inj] at he
  obtain ⟨a,ha⟩ := conjugate_of_real_part _ _ he
  change _ - log (marginal W p (representative (β*potential (loop p V)/β))) = _
  rw [mul_div_cancel_left₀ _ hβ]
  rw [Thermal.potential_eq,scalar_eq_quaternion_re]
  rw [ha,marginal_conjugate W hG]

def fourthTaylor (f : C(ℝ,ℝ)) : C(ℝ,ℝ) where
  toFun x := taylorWithinEval f 4 (Set.Ici 0) 0 x
  continuous_toFun := by
    simp only [taylorWithinEval_succ,taylor_within_zero_eval]
    fun_prop

def score (W : C(Field n,ℝ)) (hW : ∀ V, 0 < W V) (β : ℝ) (p : Plaquette 4 n) :=
  let f := logProfile W hW β p
  f - fourthTaylor f

@[simp] theorem score_zero (W : C(Field n,ℝ)) (hW : ∀ V, 0 < W V)
    (β : ℝ) (p : Plaquette 4 n) : score W hW β p 0 = 0 := by
  simp [score,fourthTaylor,taylorWithinEval_succ,taylor_within_zero_eval]

/-- A continuous representative on the real line. Only the interval
from zero through twice β is sampled by Wilson configurations. -/
def radial (β : ℝ) (p : Plaquette 4 n) : C(ℝ,ℝ) :=
  logProfile _ (coupled_pos β) β p

theorem radial_loop {β : ℝ} (hβ : β ≠ 0) (p : Plaquette 4 n) (V : Field n) :
    radial β p (β*SU2WilsonAssembly.ScaleTwo.plaquetteAction p V) = action β p (loop p V) := by
  rw [SU2WilsonAssembly.ScaleTwo.plaquetteAction_apply]
  change action β p (representative (β*potential (loop p V)/β)) = _
  rw [mul_div_cancel_left₀ _ hβ]
  exact action_eq β p _ _ (potential_representative (potential_bounds _))

lemma representative_two : quaternion (representative 2) = -1 := by
  change (sphereHomeomorph (representative 2)).val = _
  unfold representative
  dsimp only
  rw [sphereHomeomorph.apply_symm_apply]
  change axialPoint (min 1 (max (-1:ℝ) (1-2))) = _
  apply Quaternion.ext <;> norm_num [axialPoint]

/-- The subtracted polynomial is a separate argument. Its coefficients
may depend on temperature, volume and the orientation of the face. -/
def remainder (β : ℝ) (p : Plaquette 4 n) (P : C(ℝ,ℝ)) := radial β p - P

theorem remainder_eq {β : ℝ} (hβ : β ≠ 0) (p : Plaquette 4 n) (P : C(ℝ,ℝ))
    (y : ℝ) : remainder β p P (β*y) = action β p (representative y) - P (β*y) := by
  change action β p (representative (β*y / β)) - _ = _
  rw [mul_div_cancel_left₀ _ hβ]

theorem square_bound {β C y : ℝ} (hβ : 0 < β) (p : Plaquette 4 n) (P : C(ℝ,ℝ))
    (hy : y ∈ Set.Icc (0:ℝ) 2) (hp : |P (β*y) / β| ≤ C*y) :
    (remainder β p P (β*y) / β)^2 ≤ (64+4*C^2)*y := by
  rw [remainder_eq hβ.ne',sub_div]
  have h₁ : |action β p (representative y)/β| ≤ 4*‖quaternion (representative y)-1‖ := by
    rw [abs_div,abs_of_pos hβ]
    rw [div_le_iff₀ hβ]
    exact (action_abs hβ.le _ _).trans_eq (by ring)
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) h₁ 2
  rw [sq_abs,mul_pow,norm_quaternion_sub_one_sq,
    potential_representative hy] at h₂
  have h₃ := pow_le_pow_left₀ (abs_nonneg _) hp 2
  rw [sq_abs,mul_pow] at h₃
  have h₄ := mul_le_mul_of_nonneg_left (show y^2 ≤ 2*y by nlinarith only [hy.1,hy.2])
    (sq_nonneg C)
  nlinarith only [h₂,h₃,h₄,sq_nonneg (action β p (representative y)/β + P (β*y)/β)]

/-- A constrained lower certificate needs only the four link penalties.
Every other link in the true normalized integral is allowed to vary. -/
theorem local_lower (p : Plaquette 4 n) (g : SU2) {c : ℝ}
    (h : ∀ (U : Field (doubleIndex n)) (v : Fin 4 → SU2), holonomy v = g →
      c ≤ SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U +
        4 * ∑ i, (‖mean U (linkAt p i)‖ - pairing (v i) (mean U (linkAt p i)))) :
    c ≤ minimum p g := by
  obtain ⟨V,U,hg,he⟩ := minimum_attained p g
  rw [← he]
  refine (h U (fun i => V (linkAt p i)) hg).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
  let f (e : Link 4 n) := ‖mean U e‖ - pairing (V e) (mean U e)
  change ∑ i, f (linkAt p i) ≤ ∑ e, f e
  rw [← sum_image (f := f) (linkAt_injective p).injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun e _ _ => sub_nonneg.mpr (abs_le.mp (abs_pairing_le (V e) (mean U e))).2)

/-- An explicit finite-volume sufficient condition for the antipodal
test. The two inputs are a classical energy lower bound and the price
of the subtracted polynomial at the endpoint. -/
theorem antipodal_test {r β : ℝ} (hr : 1280000 ≤ r)
    (hn : (doubleIndex n:ℝ)+3 ≤ r^4) (hβ : r^18 ≤ β) (p : Plaquette 4 n) (P : C(ℝ,ℝ))
    (he : 377/100 ≤ minimum p (representative 2))
    (hp : P (2*β)/β ≤ 2593/1000) :
    4 - 2*√2 < 147/125 ∧ 147/125 ≤ remainder β p P (2*β) / β := by
  have hr' : 1 ≤ r := by linarith
  have hh : 1 ≤ β := (one_le_pow₀ hr').trans hβ
  have hc := (abs_le.mp (comparison_window hr' hn hβ p (representative 2))).1
  have hd : 1280/r ≤ 1/1000 := (div_le_iff₀ (by linarith : 0 < r)).mpr (by linarith)
  constructor
  · have hs : (1414/1000:ℝ) < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
    linarith only [hs]
  · rw [mul_comm (2:ℝ),remainder_eq (by linarith : β ≠ 0),sub_div,mul_comm β]
    linarith only [hc,hd,he,hp]

open SU2WilsonAssembly.ScaleTwo (plaquetteAction plaquetteAction_apply)
open WilsonCollectiveResponse.LocalRetention (value)

/-- A sufficient polynomial bound on the physical interval. It is
independent of how the continuous function was extended outside. -/
def PriceBound (β : ℝ) (P : C(ℝ,ℝ)) :=
  ∀ y ∈ Set.Icc (0:ℝ) 2, |P (β*y)/β| ≤ 4*y

lemma potential_le_chord (g : SU2) : potential g ≤ ‖quaternion g - 1‖ := by
  obtain ⟨hl,hu⟩ := potential_bounds g
  nlinarith only [hl,hu,norm_nonneg (quaternion g-1),norm_quaternion_sub_one_sq g]

theorem remainder_abs {β : ℝ} (hβ : 0 < β) (p : Plaquette 4 n) (P : C(ℝ,ℝ))
    (hP : PriceBound β P) (V : Field n) :
    |remainder β p P (β * plaquetteAction p V)| ≤ 8*β*‖quaternion (loop p V)-1‖ := by
  have hc := hP _ (potential_bounds (loop p V))
  rw [abs_div,abs_of_pos hβ,div_le_iff₀ hβ] at hc
  rw [remainder,ContinuousMap.sub_apply,radial_loop hβ.ne',plaquetteAction_apply]
  refine (abs_sub _ _).trans ((add_le_add (action_abs hβ.le p (loop p V)) hc).trans ?_)
  · linarith only [mul_le_mul_of_nonneg_right (potential_le_chord (loop p V)) hβ.le]

theorem value_abs {β : ℝ} (hβ : 0 < β) (P : Plaquette 4 n → C(ℝ,ℝ))
    (A : Finset (Plaquette 4 n)) (hP : ∀ p ∈ A, PriceBound β (P p)) (V : Field n) :
    |value β (fun p => remainder β p (P p)) A V| ≤ 48*β*fieldChordDistance V 1 := by
  let F (p : Plaquette 4 n) := ∑ i, fieldChord V 1 (linkAt p i)
  have he (p : Plaquette 4 n) : ‖quaternion (loop p V)-1‖ ≤ F p := by
    have hh := norm_holonomy_difference_le (fun i => V (linkAt p i)) (fun _ => 1)
    rw [show holonomy (fun _ => (1:SU2)) = 1 by simp [holonomy],quaternion_one] at hh
    exact hh
  change |∑ p ∈ A, remainder β p (P p) (β*plaquetteAction p V)| ≤ _
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ p ∈ A, (8*β*F p) := sum_le_sum (fun p hp =>
      (remainder_abs hβ p (P p) (hP p hp) V).trans (mul_le_mul_of_nonneg_left (he p) (by positivity)))
    _ ≤ ∑ p, (8*β*F p) := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun p _ _ => mul_nonneg (by positivity) ((norm_nonneg _).trans (he p)))
    _ = _ := by
      unfold F fieldChordDistance
      rw [← mul_sum,SU2WilsonAveragedCurvature.sum_linkAt_total]
      ring

end Mettapedia.QuantumTheory.YangMills.WilsonHolonomyMarginal
