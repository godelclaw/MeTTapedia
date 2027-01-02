import Mettapedia.QuantumTheory.YangMills.WilsonHolonomyMarginal

/-!
# How much to retain when subsequent densities are tested

Integrating the later kernels before charging a middle field gives an
additional cost. Only the first kernel in the continuation sees the
middle field. Consequently the log sensitivity of the entire continuation
is bounded independently of its length. This yields a converse to
pointwise charging, with an explicit finite volume error.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Finset MeasureTheory Real
open scoped Classical Quaternion

namespace Mettapedia.QuantumTheory.YangMills.WilsonCollectiveResponse.HistoryRetention
open StrongCouplingCrossing (Site Link)
open WilsonDyadicGeometry SU2WilsonCoordinates
open SU2WilsonBlockPilot (SU2)
open SU2WilsonAveragedBlock SU2WilsonAveragedFiniteEnergy
open WilsonBlockElimination (partition_pos)
open CompactTransferGap.IntegralKernel (integrable_continuous_fun)
open WilsonHolonomyMarginal (log_integral_le log_coupled_le chord_symm evaluation)
variable {n : ℕ} {β : ℝ}

/-- The adjoint of one actual normalized Haar step on densities. -/
def pull (β : ℝ) (f : C(Field n,ℝ)) : C(Field (doubleIndex n),ℝ) where
  toFun U := ∫ V, density n (4*β) (V,U) * f V
  continuous_toFun := by
    have hc := continuous_parametric_integral_of_continuous (μ := (volume : Measure (Field n)))
      (f := fun U : Field (doubleIndex n) => fun V => density n (4*β) (V,U) * f V)
      (by fun_prop) (s := Set.univ) isCompact_univ
    simpa only [Measure.restrict_univ] using hc

theorem dual (β : ℝ) (f : C(Field n,ℝ)) (W : C(Field (doubleIndex n),ℝ)) :
    (∫ V, coarseDensity n (4*β) W V * f V) = ∫ U, W U * pull β f U := by
  change (∫ V, (∫ U, W U * density n (4*β) (V,U)) * f V) =
    ∫ U, W U * ∫ V, density n (4*β) (V,U) * f V
  simp_rw [← integral_mul_const,← integral_const_mul,mul_assoc]
  have hc : Continuous (fun p : Field n × Field (doubleIndex n) =>
      W p.2 * (density n (4*β) p * f p.1)) := by fun_prop
  exact integral_integral_swap (hc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))

def future (n : ℕ) (β : ℝ) (V : Field n) :
    (j : ℕ) → C(Field (scaleIndex n (j+1)),ℝ)
  | 0 => ⟨fun U => density n (4*β) (V,U),by fun_prop⟩
  | j+1 => pull β (future n β V j)

theorem integrate (n : ℕ) (β : ℝ) (V : Field n) :
    ∀ j (W : C(Field (scaleIndex n (j+1)),ℝ)),
      SU2WilsonAveragedChain.density n (4*β) (j+1) W V =
        ∫ U, W U * future n β V j U := by
  intro j
  induction j with
  | zero => intro W; rfl
  | succ j ih =>
    intro W
    rw [SU2WilsonAveragedChain.density,ih,future]
    exact dual β (future n β V j) W

lemma kernel_change (hβ : 0 ≤ β) (V : Field n) (U U' : Field (doubleIndex n)) :
    log (density n (4*β) (V,U)) - log (density n (4*β) (V,U')) ≤
      65*β * fieldChordDistance U U' := by
  have hh := log_density_difference_le (show 0 ≤ 4*β by positivity) V V U U'
  rw [fieldChordDistance_self,mul_zero,add_zero] at hh
  exact (le_abs_self _).trans (hh.trans (by ring_nf; exact le_rfl))

theorem pull_change (hβ : 0 ≤ β) {f : C(Field n,ℝ)} (hf : ∀ V, 0 < f V)
    (U U' : Field (doubleIndex n)) :
    log (pull β f U) - log (pull β f U') ≤ 65*β * fieldChordDistance U U' := by
  have hc W : Continuous (fun V => density n (4*β) (V,W) * f V) := by fun_prop
  have hp W V := mul_pos (density_pos n (4*β) (V,W)) (hf V)
  apply log_integral_le (hc U) (hc U') (hp U) (hp U')
  intro V
  simp only [log_mul (density_pos _ _ _).ne' (hf _).ne',add_sub_add_right_eq_sub]
  exact kernel_change hβ V U U'

lemma pull_pos {f : C(Field n,ℝ)} (hf : ∀ V, 0 < f V) (U : Field (doubleIndex n)) :
    0 < pull β f U :=
  partition_pos volume ⟨fun V => density n (4*β) (V,U) * f V,by fun_prop⟩
    (fun V => mul_pos (density_pos _ _ _) (hf V))

lemma pull_le {p : ℝ} {f : C(Field n,ℝ)} (hf : ∀ V, f V ≤ p)
    (U : Field (doubleIndex n)) :
    pull β f U ≤ p := by
  calc
    _ ≤ ∫ V, density n (4*β) (V,U) * p := by
      exact integral_mono (integrable_continuous_fun volume (by fun_prop :
        Continuous (fun V => density n (4*β) (V,U) * f V)))
        (integrable_continuous_fun volume (by fun_prop : Continuous
          (fun V => density n (4*β) (V,U) * p)))
        fun V => mul_le_mul_of_nonneg_left (hf V) (density_pos _ _ _).le
    _ = _ := by rw [integral_mul_const,integral_density,one_mul]

/-- Terminal log peak and middle sensitivity of a continuation. -/
structure Channel (n : ℕ) (β : ℝ) where
  K : C(Field n,ℝ)
  p : ℝ
  pos : ∀ U, 0 < K U
  peak : ∀ U, K U ≤ Real.exp p
  sensitivity : ∀ U U', log (K U) - log (K U') ≤ 65*β * fieldChordDistance U U'

def channel (n : ℕ) (hβ : 0 ≤ β) (V : Field n) (j : ℕ) :
    Channel (scaleIndex n (j+1)) β where
  K := future n β V j
  p := peaks n β
  pos := by
    induction j with
    | zero => intro U; exact density_pos n (4*β) (V,U)
    | succ j ih => exact pull_pos (β := β) ih
  peak := by
    induction j with
    | zero => intro U; exact kernel_peak hβ V U
    | succ j ih => exact pull_le (β := β) ih
  sensitivity := by
    cases j with
    | zero => exact kernel_change hβ V
    | succ j =>
      have hp : ∀ U, 0 < future n β V j U := by
        induction j with
        | zero => intro U; exact density_pos n (4*β) (V,U)
        | succ j ih => exact pull_pos (β := β) ih
      exact pull_change hβ hp

abbrev Gauge (n : ℕ) := Site 4 n → SU2

lemma gauge_chord (g : Gauge n) (U V : Field n) :
    fieldChordDistance (gaugeAct g U) (gaugeAct g V) = fieldChordDistance U V := by
  apply sum_congr rfl
  intro l _
  unfold fieldChord gaugeAct
  simp only [quaternion_mul,← sub_mul,← mul_sub,norm_mul,norm_quaternion,one_mul,mul_one]

lemma gauge_comp (g f : Gauge n) (U : Field n) :
    gaugeAct g (gaugeAct f U) = gaugeAct (g*f) U := by
  funext l
  simp only [gaugeAct,Pi.mul_apply,mul_inv_rev,mul_assoc]

lemma gauge_identity (U : Field n) :
    gaugeAct (1 : Gauge n) U = U := by
  funext l
  simp [gaugeAct]

variable {ι : Type*} (C : ι → Channel n β)

def loss (i : ι) (V : Field n) :=
  generatedCost n β V + (C i).p - log ((C i).K V)

private lemma loss_eq (i : ι) (V : Field n) :
    loss C i V = peaks n β - log (coupledDensity n 4 β V) + (C i).p - log ((C i).K V) := rfl

theorem loss_ge (i : ι) (V : Field n) :
    generatedCost n β V ≤ loss C i V := by
  have hh := Real.log_le_log ((C i).pos V) ((C i).peak V)
  rw [Real.log_exp] at hh
  unfold loss
  linarith only [hh]

theorem loss_change (hβ : 0 ≤ β) (i : ι) (U V : Field n) :
    loss C i U - loss C i V ≤ 69*β * fieldChordDistance U V := by
  have h := (C i).sensitivity V U
  have h' := log_coupled_le hβ V U
  rw [chord_symm V U] at h h'
  rw [loss_eq,loss_eq]
  linarith only [h,h']

/-- The extra cost must be common to all tested channels and every
representative of the same middle gauge orbit. -/
def budget (V : Field n) := ⨅ w : ι × Gauge n, loss C w.1 (gaugeAct w.2 V)

theorem le_budget [Nonempty ι] (V : Field n) {a : ℝ}
    (h : ∀ i g, a ≤ loss C i (gaugeAct g V)) : a ≤ budget C V :=
  le_ciInf fun w => h w.1 w.2

theorem budget_ge [Nonempty ι] (V : Field n) :
    generatedCost n β V ≤ budget C V := by
  refine le_budget C V fun i g => ?_
  simpa only [generatedCost_gauge] using loss_ge C i (gaugeAct g V)

theorem budget_le (V : Field n) (i : ι) (g : Gauge n) :
    budget C V ≤ loss C i (gaugeAct g V) := by
  refine ciInf_le (f := fun w : ι × Gauge n => loss C w.1 (gaugeAct w.2 V)) ?_ (i,g)
  refine ⟨generatedCost n β V,?_⟩
  rintro _ ⟨⟨j,f⟩,rfl⟩
  simpa only [generatedCost_gauge] using loss_ge C j (gaugeAct f V)

theorem budget_gauge [Nonempty ι] (g : Gauge n) (V : Field n) :
    budget C (gaugeAct g V) = budget C V := by
  apply le_antisymm
  · apply le_budget
    intro i f
    simpa only [gauge_comp,inv_mul_cancel_right] using
      budget_le C (gaugeAct g V) i (f*g⁻¹)
  · apply le_budget
    intro i f
    rw [gauge_comp]
    exact budget_le C V i _

theorem budget_change [Nonempty ι] (hβ : 0 ≤ β) (U V : Field n) :
    budget C U - budget C V ≤ 69*β * fieldChordDistance U V := by
  rw [sub_le_comm]
  apply le_budget
  intro i g
  have h := loss_change C hβ i (gaugeAct g U) (gaugeAct g V)
  rw [gauge_chord] at h
  linarith only [h,budget_le C U i g]

theorem continuous_budget [Nonempty ι] (hβ : 0 ≤ β) : Continuous (budget C) := by
  refine continuous_iff_continuousAt.mpr fun U => tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have hc : Continuous (fun V => 69*β * fieldChordDistance V U) := by
    unfold fieldChordDistance fieldChord
    fun_prop
  refine squeeze_zero (fun V => norm_nonneg _)
    (g := fun V => 69*β * fieldChordDistance V U) ?_ ?_
  · intro V
    have hh := budget_change C hβ U V
    rw [chord_symm] at hh
    rw [Real.norm_eq_abs]
    exact abs_sub_le_iff.mpr ⟨budget_change C hβ V U,hh⟩
  · simpa only [fieldChordDistance_self,mul_zero] using hc.tendsto U

def changed (β : ℝ) (D : C(Field n,ℝ)) : C(Field n,ℝ) :=
  ⟨fun V => coupledDensity n 4 β V * Real.exp (D V), by fun_prop⟩

def pressure (i : ι) (D : C(Field n,ℝ)) :=
  log (∫ V, changed β D V * (C i).K V) - (peaks n β + (C i).p)

lemma log_weight (i : ι) (D : C(Field n,ℝ)) (V : Field n) :
    log (changed β D V * (C i).K V) =
      peaks n β + (C i).p + (D V - loss C i V) := by
  have hp := coupled_pos β V
  simp only [changed,ContinuousMap.coe_mk,log_mul
    (mul_pos hp (Real.exp_pos (D V))).ne' ((C i).pos V).ne',
    log_mul hp.ne' (Real.exp_pos _).ne',Real.log_exp,loss_eq]
  ring

lemma integral_pos (i : ι) (D : C(Field n,ℝ)) :
    0 < ∫ V, changed β D V * (C i).K V :=
  partition_pos volume (changed β D * (C i).K)
    (fun V => mul_pos (mul_pos (coupled_pos β V) (Real.exp_pos _)) ((C i).pos V))

theorem pressure_le {D : C(Field n,ℝ)} {a : ℝ}
    (h : ∀ V, D V - budget C V ≤ a) (i : ι) :
    pressure C i D ≤ a := by
  have he : (∫ V, changed β D V * (C i).K V) ≤
      ∫ _ : Field n, Real.exp (peaks n β + (C i).p + a) := by
    apply integral_mono (integrable_continuous_fun _
      ((changed β D).continuous.mul (C i).K.continuous)) (integrable_const _)
    intro V
    change changed β D V * (C i).K V ≤ Real.exp (peaks n β + (C i).p + a)
    have hpos : 0 < changed β D V * (C i).K V :=
      mul_pos (mul_pos (coupled_pos β V) (Real.exp_pos (D V))) ((C i).pos V)
    rw [← log_le_log_iff hpos (Real.exp_pos _),Real.log_exp]
    have hb := budget_le C V i 1
    rw [gauge_identity] at hb
    rw [log_weight]
    linarith only [h V,hb]
  rw [integral_const,probReal_univ,one_smul] at he
  have hh := Real.log_le_log (integral_pos C i D) he
  rw [Real.log_exp] at hh
  unfold pressure
  linarith only [hh]

def Controlled (D : C(Field n,ℝ)) (L : ℝ) :=
  ∀ U V, D U - D V ≤ L * fieldChordDistance U V

def Invariant (D : C(Field n,ℝ)) :=
  ∀ (g : Gauge n) V, D (gaugeAct g V) = D V

/-- Detect an excess by testing the integral on a single gauge orbit.
Only the number of middle links enters the evaluation price. -/
theorem detect (hβ : 0 ≤ β) {D : C(Field n,ℝ)} {L : ℝ}
    (hd : Controlled D L) (i : ι) (V : Field n) :
    D V - loss C i V ≤ pressure C i D + WilsonHolonomyMarginal.price n (69*β+L) := by
  let f := fun U => changed β D U * (C i).K U
  have hc : Continuous f := (changed β D).continuous.mul (C i).K.continuous
  have hp (U : Field n) : 0 < f U :=
    mul_pos (mul_pos (coupled_pos β U) (Real.exp_pos _)) ((C i).pos U)
  have he : log (f V) - log (∫ U, f U) ≤ WilsonHolonomyMarginal.price n (69*β+L) := by
    refine evaluation V (69*β+L) hc hp ?_
    intro U
    simp only [f,log_weight]
    have hh := hd V U
    rw [chord_symm] at hh
    linarith only [hh,loss_change C hβ i U V]
  unfold f at he
  rw [log_weight] at he
  unfold pressure
  linarith only [he]

theorem converse [Nonempty ι] (hβ : 0 ≤ β) {D : C(Field n,ℝ)} {a L : ℝ}
    (hd : Controlled D L) (hg : Invariant D) (h : ∀ i, pressure C i D ≤ a) (V : Field n) :
    D V - budget C V ≤ a + WilsonHolonomyMarginal.price n (69*β+L) := by
  rw [sub_le_comm]
  apply le_budget
  intro i g
  have hh := detect C hβ hd i (gaugeAct g V)
  rw [hg] at hh
  linarith only [hh,h i]

/-- At every continuation, including the identity field in particular,
the price refers to the actual generated density. -/
theorem channel_pressure (n : ℕ) (hβ : 0 ≤ β) (V : Field n) (j : ℕ)
    (D : C(Field (scaleIndex n (j+1)),ℝ)) :
    pressure (fun _ : Unit => channel n hβ V j) () D =
      log (SU2WilsonAveragedChain.density n (4*β) (j+1) (changed β D) V) -
        (peaks (scaleIndex n (j+1)) β + peaks n β) := by
  rw [integrate]
  rfl

lemma aligned_peak (n : ℕ) (β : ℝ) :
    log (density n (4*β) (1,1)) = peaks n β := by
  rw [log_density_eq_sum]
  simp only [SU2WilsonAveragedLimit.mean_one,Pi.one_apply,sum_const,card_univ,
    nsmul_eq_mul,peaks]

lemma pull_price (hβ : 0 ≤ β) (c : Channel n β) :
    log (c.K 1) + peaks n β - log (pull β c.K 1) ≤
      WilsonHolonomyMarginal.price n (69*β) := by
  let f := fun V => density n (4*β) (V,1) * c.K V
  have hc : Continuous f := by unfold f; fun_prop
  have hp (V : Field n) : 0 < f V := mul_pos (density_pos _ _ _) (c.pos _)
  have he : log (f 1) - log (∫ U, f U) ≤ WilsonHolonomyMarginal.price n (69*β) := by
    refine evaluation 1 (69*β) hc hp ?_
    intro U
    have hh := log_density_difference_le (show 0 ≤ 4*β by positivity)
      (1 : Field n) U 1 1
    rw [fieldChordDistance_self,mul_zero,zero_add,chord_symm 1 U] at hh
    have hj := c.sensitivity 1 U
    rw [chord_symm 1 U] at hj
    simp only [f,Real.log_mul (density_pos _ _ _).ne' (c.pos _).ne']
    linarith only [hj,(le_abs_self _).trans hh]
  unfold f at he
  rw [Real.log_mul (density_pos _ _ _).ne' (c.pos _).ne',aligned_peak,add_comm] at he
  exact he

def intermediatePrice (n j : ℕ) (β : ℝ) :=
  ∑ r ∈ range j, (WilsonHolonomyMarginal.price (scaleIndex n (r+1)) (69*β) -
    peaks (scaleIndex n (r+1)) β)

theorem identity_loss (n j : ℕ) (hβ : 0 ≤ β) :
    peaks n β - log (future n β 1 j 1) ≤ intermediatePrice n j β := by
  induction j with
  | zero =>
    change peaks n β - log (density n (4*β) (1,1)) ≤ _
    simp [aligned_peak,intermediatePrice]
  | succ j ih =>
    have hh := pull_price hβ (channel n hβ 1 j)
    change log (future n β 1 j 1) + peaks (scaleIndex n (j+1)) β -
      log (pull β (future n β 1 j) 1) ≤ _ at hh
    unfold intermediatePrice at ih ⊢
    rw [sum_range_succ,future]
    linarith! only [ih,hh]

theorem identity_lower (n j : ℕ) (hβ : 0 ≤ β)
    {D : C(Field (scaleIndex n (j+1)),ℝ)} {L : ℝ} (hd : Controlled D L)
    (hD : D 1 = 0) :
    -(WilsonHolonomyMarginal.finePrice (scaleIndex n (j+1)) β +
      WilsonHolonomyMarginal.price (scaleIndex n (j+1)) (69*β + L) +
      intermediatePrice n j β) ≤
      log (SU2WilsonAveragedChain.density n (4*β) (j+1) (changed β D) 1) -
        (peaks (scaleIndex n (j+1)) β + peaks n β) := by
  have hu := WilsonHolonomyMarginal.generatedCost_upper hβ (1 : Field (scaleIndex n (j+1))) 1
  simp only [SU2WilsonAveragedClassical.classicalAction,SU2WilsonAveragedLimit.action_one,
    SU2WilsonAveragedLimit.softPenalty_one,mul_zero,add_zero,zero_add] at hu
  rw [← channel_pressure n hβ 1 j D]
  have hh := detect (fun _ : Unit => channel n hβ 1 j) hβ hd () 1
  rw [hD] at hh
  simp only [loss,channel] at hh
  linarith! only [hh,hu,identity_loss n j hβ]

variable [Nonempty ι]

/-- At fraction t of positive restoration, F-(1-t)G is put back
in the integral. The retained amount G must be nonnegative. -/
def restored (F G : C(Field n,ℝ)) (t : ℝ) : C(Field n,ℝ) :=
  ⟨fun V => F V - (1-t) * G V, by fun_prop⟩

def least (hβ : 0 ≤ β) (F : C(Field n,ℝ)) (t : ℝ) : C(Field n,ℝ) :=
  ⟨fun V => max 0 (F V - budget C V) / (1-t),
    (continuous_const.max (F.continuous.sub (continuous_budget C hβ))).div_const _⟩

theorem least_nonneg (hβ : 0 ≤ β) (F : C(Field n,ℝ)) {t : ℝ} (ht : t < 1)
    (V : Field n) : 0 ≤ least C hβ F t V :=
  div_nonneg (le_max_left _ _) (sub_nonneg.mpr ht.le)

theorem least_invariant (hβ : 0 ≤ β) {F : C(Field n,ℝ)} (hf : Invariant F)
    (t : ℝ) : Invariant (least C hβ F t) := by
  intro g V
  simp only [least,ContinuousMap.coe_mk,hf g V,budget_gauge]

theorem restored_least (hβ : 0 ≤ β) (F : C(Field n,ℝ)) {t : ℝ} (ht : t < 1)
    (V : Field n) :
    restored F (least C hβ F t) t V = min (F V) (budget C V) := by
  change F V - (1-t) * (max 0 (F V - budget C V) / (1-t)) = _
  rw [mul_div_cancel₀ _ (sub_pos.mpr ht).ne']
  rcases le_total (F V) (budget C V) with h|h
  · rw [max_eq_left (sub_nonpos.mpr h),sub_zero,min_eq_left h]
  · rw [max_eq_right (sub_nonneg.mpr h),sub_sub_cancel,min_eq_right h]

theorem least_sufficient (hβ : 0 ≤ β) (F : C(Field n,ℝ)) {t : ℝ} (ht : t < 1)
    (i : ι) : pressure C i (restored F (least C hβ F t) t) ≤ 0 := by
  apply pressure_le
  intro V
  rw [restored_least C hβ F ht]
  exact sub_nonpos.mpr (min_le_right _ _)

/-- Within the specified error, this much retention is also necessary
for the integrated tests. No pointwise estimate on lifts is assumed. -/
theorem least_necessary (hβ : 0 ≤ β) (F G : C(Field n,ℝ)) {t a L : ℝ} (ht : t < 1)
    (hg : ∀ V, 0 ≤ G V) (hd : Controlled (restored F G t) L)
    (hi : Invariant (restored F G t)) (hp : ∀ i, pressure C i (restored F G t) ≤ a)
    (V : Field n) :
    (1-t) * (least C hβ F t V - G V) ≤ max 0 (a + WilsonHolonomyMarginal.price n (69*β+L)) := by
  have hh := converse C hβ hd hi hp V
  change F V - (1-t) * G V - budget C V ≤ _ at hh
  change (1-t) * (max 0 (F V - budget C V) / (1-t) - G V) ≤ _
  rw [mul_sub,mul_div_cancel₀ _ (sub_pos.mpr ht).ne',sub_le_iff_le_add]
  have hpos := mul_nonneg (sub_nonneg.mpr ht.le) (hg V)
  exact max_le (add_nonneg (le_max_left _ _) hpos)
    ((show F V - budget C V ≤ a + WilsonHolonomyMarginal.price n (69*β+L) +
      (1-t)*G V by linarith only [hh]).trans (add_le_add_left (le_max_right _ _) _))

theorem excess (hβ : 0 ≤ β) (F r : C(Field n,ℝ)) {t : ℝ} (ht : t < 1)
    (V : Field n) (hr : 0 ≤ r V) :
    (1-t) * (least C hβ (F+r) t V - least C hβ F t V) ∈ Set.Icc (0:ℝ) (r V) := by
  let a := F V - budget C V
  change (1-t) * (max 0 (F V + r V - budget C V) / (1-t) -
      max 0 a / (1-t)) ∈ _
  rw [mul_sub,mul_div_cancel₀ _ (sub_pos.mpr ht).ne',
    mul_div_cancel₀ _ (sub_pos.mpr ht).ne',add_sub_right_comm]
  change max 0 (a+r V) - max 0 a ∈ _
  have hx : max 0 (a+r V) ≤ r V + max 0 a :=
    max_le (add_nonneg hr (le_max_left _ _)) (by linarith only [le_max_right (0:ℝ) a])
  exact ⟨sub_nonneg.mpr (max_le_max le_rfl (le_add_of_nonneg_right hr)),sub_le_iff_le_add.mpr hx⟩

theorem reserve (hβ : 0 ≤ β) (F r : C(Field n,ℝ)) {t z : ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) (1/21)) (hz : z ∈ Set.Icc (0:ℝ) 1)
    (V : Field n) (hr : r V ≤ generatedCost n β V / 100000)
    (hf : F V ≤ 127/10 * generatedCost n β V) :
    let G := least C hβ (F+r) t V
    z * (F V - G) + t * G ≤ budget C V - r V := by
  intro G
  have ht' : t < 1 := by linarith only [ht.2]
  have hg := budget_ge C V
  have hp := restored_least C hβ (F+r) ht' V
  have hb : F V + r V - (1-t)*G ≤ budget C V := hp.trans_le (min_le_right _ _)
  rcases le_total G (F V) with h|h
  · linarith only [hb,mul_le_of_le_one_left (sub_nonneg.mpr h) hz.2]
  have he : z * (F V - G) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hz.1 (sub_nonpos.mpr h)
  by_cases hg' : F V + r V ≤ budget C V
  · have hz' : G = 0 := by
      change max 0 (F V + r V - budget C V) / (1-t) = 0
      rw [max_eq_left (sub_nonpos.mpr hg'),zero_div]
    have hn := generatedCost_nonneg hβ V
    rw [hz',mul_zero,add_zero]
    rw [hz'] at he
    linarith only [he,hr,hg,hn]
  have hh : F V + r V - (1-t)*G = budget C V :=
    hp.trans (min_eq_right (not_le.mp hg').le)
  have hg0 : 0 ≤ G := least_nonneg C hβ (F+r) ht' V
  have ht0 := mul_le_mul_of_nonneg_right ht.2 hg0
  linarith only [he,hg,hr,hf,hh,ht0,hg0]

/-- The integrated absolute response to a product of insertions.
The reserve has to be present only where this product is nonzero. -/
theorem activity (hβ : 0 ≤ β) (F r J : C(Field n,ℝ)) {z t s : ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) (1/21)) (hz : z ∈ Set.Icc (0:ℝ) 1)
    (hr : ∀ V, r V ≤ generatedCost n β V / 100000)
    (hf : ∀ V, F V ≤ 127/10 * generatedCost n β V)
    (hs : ∀ V, J V ≠ 0 → s ≤ r V)
    (hj : ∀ V, |J V| ≤ Real.exp (t * least C hβ (F+r) t V)) (i : ι) :
    let G := least C hβ (F+r) t
    let W := changed β (z • (F-G))
    (∫ V, |W V * J V| * (C i).K V) ≤ Real.exp (peaks n β + (C i).p - s) := by
  intro G W
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun V =>
    mul_nonneg (abs_nonneg _) ((C i).pos V).le)
    (integrable_const (Real.exp (peaks n β + (C i).p - s))) ?_).trans ?_
  case refine_2 => simp
  filter_upwards with V
  by_cases hn : J V = 0
  · rw [hn,mul_zero,abs_zero,zero_mul]
    exact Real.exp_nonneg _
  have hw : 0 < W V := mul_pos (coupled_pos β V) (Real.exp_pos _)
  rw [abs_mul,abs_of_pos hw,mul_right_comm]
  refine (mul_le_mul_of_nonneg_left (hj V) (mul_pos hw ((C i).pos V)).le).trans ?_
  rw [← log_le_log_iff (mul_pos (mul_pos hw ((C i).pos V)) (Real.exp_pos _))
    (Real.exp_pos _),Real.log_mul (mul_pos hw ((C i).pos V)).ne' (Real.exp_pos _).ne',
    Real.log_exp,Real.log_exp]
  have hw' : log (W V * (C i).K V) = peaks n β + (C i).p +
      (z * (F V - G V) - loss C i V) := log_weight C i (z • (F-G)) V
  rw [hw']
  have hb := budget_le C V i 1
  rw [gauge_identity] at hb
  have hh : z * (F V - G V) + t * G V ≤ budget C V - r V :=
    reserve C hβ F r ht hz V (hr V) (hf V)
  change _ + t * G V ≤ _
  linarith only [hh,hb,hs V hn]

section Loop

open StrongCouplingCrossing (Plaquette linkAt linkAt_injective holonomy)
open SU2WilsonAveragedClassical SU2WilsonAveragedKernel SU2WilsonAveragedPaths

/-- A nontrivial loop of normalized mean directions costs a fixed
amount against any flat readout, even after gauge minimization. -/
theorem loop_gap (p : Plaquette 4 n) (U : Field (doubleIndex n)) (V : Field n)
    (P : Fin 4 → SU2) {r : ℝ} (hr : 0 ≤ r)
    (hn : ∀ i, r ≤ ‖mean U (linkAt p i)‖)
    (hm : ∀ i, mean U (linkAt p i) = ‖mean U (linkAt p i)‖ • quaternion (P i))
    (hv : holonomy (fun i => V (linkAt p i)) = 1) :
    r * ‖quaternion (holonomy P) - 1‖^2 ≤ 8 * softPenalty V U := by
  let d (i : Fin 4) := ‖quaternion (P i) - quaternion (V (linkAt p i))‖
  let gap (l : Link 4 n) := ‖mean U l‖ - pairing (V l) (mean U l)
  have he (i : Fin 4) : r * d i ^ 2 ≤ 2 * gap (linkAt p i) := by
    refine (mul_le_mul_of_nonneg_right (hn i) (sq_nonneg _)).trans ?_
    have h := kernel_mean_chord_sq (quaternion (P i)) (V (linkAt p i))
    rw [norm_quaternion,norm_sub_rev,sub_self,zero_pow (by decide : 2 ≠ 0),zero_add] at h
    have hh : pairing (V (linkAt p i)) (mean U (linkAt p i)) =
        ‖mean U (linkAt p i)‖ * pairing (V (linkAt p i)) (quaternion (P i)) := by
      conv_lhs => rw [hm i]
      rw [pairing,inner_smul_right]
      rfl
    unfold gap d
    rw [h,hh]
    ring_nf
    exact le_rfl
  have ha := norm_holonomy_difference_le P (fun i => V (linkAt p i))
  rw [hv,quaternion_one] at ha
  have hb := sq_sum_le_card_mul_sum_sq (s:=univ) (f:=d)
  rw [card_univ,Fintype.card_fin] at hb
  push_cast at hb
  have hh : ∑ i, gap (linkAt p i) ≤ softPenalty V U := by
    rw [← sum_image (f := gap) (linkAt_injective p).injOn]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun l _ _ => sub_nonneg.mpr (abs_le.mp (abs_pairing_le (V l) (mean U l))).2)
  have hk := sum_le_sum (s:=univ) (fun i _ => he i)
  rw [← mul_sum,← mul_sum] at hk
  linarith only [hh,hk,mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ (norm_nonneg _) ha 2).trans hb) hr]

theorem one_step_gap (hβ : 0 ≤ β) (p : Plaquette 4 n) (U : Field (doubleIndex n))
    (P : Fin 4 → SU2) {r : ℝ} (hr : 0 ≤ r)
    (hn : ∀ i, r ≤ ‖mean U (linkAt p i)‖)
    (hm : ∀ i, mean U (linkAt p i) = ‖mean U (linkAt p i)‖ • quaternion (P i)) :
    generatedCost (doubleIndex n) β U + β * r * ‖quaternion (holonomy P) - 1‖^2 / 2 ≤
      budget (fun _ : Unit => (channel n hβ 1 0 : Channel (doubleIndex n) β)) U := by
  apply le_budget
  intro _ g
  change Gauge (doubleIndex n) at g
  let a : Gauge n := fun x => g (doubleSite x)
  let V := gaugeAct (a⁻¹) (1 : Field n)
  have hv : holonomy (fun i => V (linkAt p i)) = 1 := by
    have hh := holonomy_gaugeAct (a⁻¹) (1 : Field n) p
    simpa [V,holonomy] using hh
  have hh := loop_gap p U V P hr hn hm hv
  have ha := density_gauge n (4*β) g U V
  change density n (4*β) (gaugeAct a V,gaugeAct g U) = _ at ha
  have he : gaugeAct a V = 1 := by unfold V; rw [gauge_comp,mul_inv_cancel,gauge_identity]
  rw [he] at ha
  have hL : 4*β*softPenalty V U ≤ peaks n β - log (density n (4*β) (V,U)) := by
    have hm' := sum_le_sum (s:=univ) (fun l _ =>
      relativeKernelCost_ge (show 0 ≤ 4*β by positivity) (norm_mean_le U l) (V l))
    rw [← mul_sum,sum_relativeKernelCost_eq_log_density] at hm'
    unfold peaks softPenalty
    linarith only [hm']
  change _ ≤ generatedCost (doubleIndex n) β (gaugeAct g U) + peaks n β -
    log (density n (4*β) (1,gaugeAct g U))
  rw [generatedCost_gauge,ha]
  linarith only [hL,mul_le_mul_of_nonneg_left hh hβ]

end Loop

end Mettapedia.QuantumTheory.YangMills.WilsonCollectiveResponse.HistoryRetention
