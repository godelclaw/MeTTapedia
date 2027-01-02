import Mettapedia.QuantumTheory.YangMills.WilsonRegeneratedCost
import Mettapedia.QuantumTheory.YangMills.WilsonStationarySource

/-!
# Fifth-order changes relative to the physical Wilson history

Two positive densities use the same normalized transition. Every requested
coefficient is measured afresh from their compact plaquette marginals.
A scalar cutoff leaves all other terms inside the generated density.
We compare the resulting iteration with the joint Haar integral and
bound the total debit on a single shared history.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
open MeasureTheory Finset Real
open scoped Classical Quaternion

namespace Mettapedia.QuantumTheory.YangMills.WilsonStationaryExtraction

open StrongCouplingCrossing (Site Plaquette)
open WilsonDyadicGeometry SU2WilsonBlockPilot SU2WilsonAveragedBlock
open SU2WilsonAveragedClassical SU2WilsonAveragedLaplace
open SU2WilsonAssembly.ScaleTwo (totalAction totalAction_nonneg plaquetteAction
  plaquetteAction_gauge plaquetteAction_apply)
open WilsonAntipodalEnergy WilsonRepeatedExtraction WilsonHolonomyMarginal
open WilsonCollectiveResponse.LocalRetention
open CompactTransferGap.IntegralKernel (integrable_continuous_fun)

variable {n : ℕ}

@[ext]
structure Law (n : ℕ) where
  weight : C(Field n,ℝ)
  pos : ∀ X, 0 < weight X
  invariant : ∀ (g : Site 4 n → SU2) X, weight (gaugeAct g X) = weight X

def Law.block (W : Law (doubleIndex n)) (β : ℝ) : Law n where
  weight := coarseDensity n (4*β) W.weight
  pos := coarseDensity_pos _ _ _ W.pos
  invariant := SU2WilsonAveragedGauge.coarseDensity_gauge _ _ _ W.invariant

def Law.fifth (W : Law n) (β : ℝ) (p : Plaquette 4 n) :=
  iteratedDerivWithin 5 (logProfile W.weight W.pos β p) (Set.Ici 0) 0 / 120

theorem Law.fifth_term (W : Law n) (β : ℝ) (p : Plaquette 4 n) (x : ℝ) :
    let a := logProfile W.weight W.pos β p
    taylorWithinEval a 5 (Set.Ici 0) 0 x - fourthTaylor a x = W.fifth β p * x^5 := by
  intro a
  change taylorWithinEval a (4+1) _ _ _ - taylorWithinEval a 4 _ _ _ = _
  rw [taylorWithinEval_succ,add_sub_cancel_left,smul_eq_mul]
  norm_num [fifth,a,Nat.factorial]
  ring

structure Protocol where
  marks : ℕ → (m : ℕ) → Faces m
  strength : ℕ → ℝ
  unit : ∀ i, strength i ∈ Set.Icc (0:ℝ) 1

/-- Scalar allowance at chronological index i. -/
def allowance (i : ℕ) : ℝ := (1/10^6) / 48^i

lemma allowance_pos (i : ℕ) : 0 < allowance i := by unfold allowance; positivity

theorem allowance_step (i : ℕ) : 48 * allowance (i+1) = allowance i := by
  unfold allowance
  rw [pow_succ]
  ring

def cutoff (β : ℝ) := (1+|log β|)^2

def clip (i : ℕ) (β a : ℝ) : C(ℝ,ℝ) :=
  ⟨fun x => max (-(allowance i * |x|))
    (min (allowance i * |x|) (a * min x (cutoff β) ^ 5)), by fun_prop⟩

theorem clip_bound (i : ℕ) (β a x : ℝ) :
    |clip i β a x| ≤ allowance i * |x| := by
  have hn := mul_nonneg (allowance_pos i).le (abs_nonneg x)
  rw [clip,ContinuousMap.coe_mk]
  exact abs_le.mpr ⟨le_max_left _ _,max_le ((neg_nonpos.mpr hn).trans hn) (min_le_left _ _)⟩

@[simp] theorem clip_zero (i : ℕ) (β x : ℝ) : clip i β 0 x = 0 := by
  have hn := mul_nonneg (allowance_pos i).le (abs_nonneg x)
  rw [clip,ContinuousMap.coe_mk,zero_mul,min_eq_right hn,max_eq_right (by linarith)]

theorem clip_thermal {i : ℕ} {β a x : ℝ} (hx : x ≤ cutoff β)
    (h : |a| * |x|^4 ≤ allowance i) :
    clip i β a x = a*x^5 := by
  have he : |a*x^5| ≤ allowance i * |x| := by
    rw [abs_mul,abs_pow,pow_succ,← mul_assoc]
    exact mul_le_mul_of_nonneg_right h (abs_nonneg _)
  rw [clip,ContinuousMap.coe_mk,min_eq_left hx,min_eq_right (abs_le.mp he).2,
    max_eq_right (abs_le.mp he).1]

structure Pair (n : ℕ) where
  reference : Law n
  current : Law n

namespace Pair

def block (W : Pair (doubleIndex n)) (β : ℝ) : Pair n :=
  ⟨W.reference.block β,W.current.block β⟩

variable (W : Pair n) (P : Protocol) (β : ℝ) (i : ℕ)

def difference (p : Plaquette 4 n) :=
  W.current.fifth β p - W.reference.fifth β p

def debit : C(Field n,ℝ) :=
  P.strength i • value β (fun p => clip i β (W.difference β p)) (P.marks i n)

theorem debit_gauge (g : Site 4 n → SU2) (V : Field n) :
    W.debit P β i (gaugeAct g V) = W.debit P β i V := by
  simp only [debit,ContinuousMap.smul_apply,value,ContinuousMap.coe_mk,plaquetteAction_gauge]

def change : Pair n where
  reference := W.reference
  current := {
    weight := ⟨fun X => W.current.weight X * Real.exp (W.debit P β i X),by fun_prop⟩
    pos := fun X => mul_pos (W.current.pos X) (exp_pos _)
    invariant := fun g X => by
      rw [ContinuousMap.coe_mk, W.current.invariant, W.debit_gauge]
  }

theorem debit_zero (h : W.current = W.reference) (V : Field n) :
    W.debit P β i V = 0 := by
  simp [debit,value,difference,h]

theorem debit_bound (hβ : 0 ≤ β) (V : Field n) :
    |W.debit P β i V| ≤ allowance i * β * totalAction n V := by
  let B := P.marks i n
  have ha (p : Plaquette 4 n) : 0 ≤ plaquetteAction p V := by
    rw [plaquetteAction_apply]
    exact (SU2WilsonBlockIntegration.potential_bounds _).1
  have he : ∑ p ∈ B, plaquetteAction p V ≤ totalAction n V := by
    rw [totalAction,ContinuousMap.sum_apply]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ B) fun p _ _ => ha p
  rw [debit,ContinuousMap.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg (P.unit i).1]
  refine (mul_le_of_le_one_left (abs_nonneg _) (P.unit i).2).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (mul_nonneg (allowance_pos i).le hβ))
  rw [value,ContinuousMap.coe_mk,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ => ?_)
  simpa only [abs_of_nonneg (mul_nonneg hβ (ha p)),mul_assoc] using
    clip_bound i β (W.difference β p) (β*plaquetteAction p V)

end Pair

variable (n : ℕ) (P : Protocol) (β : ℝ)

/-- Chronological index i is the time of the incoming field. The first
new score is measured after blocking, before applying its tilt. -/
def run : (j i : ℕ) → Pair (scaleIndex n j) → Pair n
  | 0,_,W => W
  | j+1,i,W => run j (i+1) ((W.block β).change P β (i+1))

theorem physical : ∀ (j i : ℕ) (W : Pair (scaleIndex n j)),
    (run n P β j i W).reference.weight =
      SU2WilsonAveragedChain.density n (4*β) j W.reference.weight := by
  intro j
  induction j with
  | zero => intro i W; rfl
  | succ j ih => intro i W; rw [run,ih]; rfl

theorem no_drift : ∀ (j i : ℕ) (W : Pair (scaleIndex n j)), W.current = W.reference →
    (run n P β j i W).current = (run n P β j i W).reference := by
  intro j
  induction j with
  | zero => intro i W h; exact h
  | succ j ih =>
    intro i W h
    rw [run]
    apply ih
    have he : (W.block β).current = (W.block β).reference := by simp [Pair.block,h]
    have hd := (W.block β).debit_zero P β (i+1) he
    have hw : ((W.block β).change P β (i+1)).current.weight =
        ((W.block β).change P β (i+1)).reference.weight := by
      ext V
      simp only [Pair.change,ContinuousMap.coe_mk,hd,Real.exp_zero,mul_one,he]
    exact Law.ext hw

/-- Total of all signed insertions on this one history. The kernel
normalizations remain in historyKernel. -/
def ledger : (j i : ℕ) → Pair (scaleIndex n (j+1)) → C(Field n × History n j,ℝ)
  | 0,i,W => ⟨fun p => (W.block β).debit P β (i+1) p.1,
      ((W.block β).debit P β (i+1)).continuous.comp continuous_fst⟩
  | j+1,i,W =>
      let Z := W.block β
      let D := ledger j (i+1) (Z.change P β (i+1))
      ⟨fun p => Z.debit P β (i+1) (finestField n j p.2.2) + D (p.1,p.2.2),
       ((Z.debit P β (i+1)).continuous.comp
         ((continuous_finestField n j).comp continuous_snd.snd)).add
           (D.continuous.comp (continuous_fst.prodMk continuous_snd.snd))⟩

private theorem scale_budget (hβ : 0 ≤ β) (i : ℕ) {m : ℕ} (V : Field m)
    (U : Field (doubleIndex m)) {a : ℝ} (ha : totalAction m V ≤ a) :
    allowance (i+1) * β * totalAction m V + allowance (i+1) * β * a ≤
    allowance i * β * (classicalAction 4 V U + a - totalAction m V) := by
  have hn := mul_nonneg (allowance_pos (i+1)).le hβ
  have hh := mul_le_mul_of_nonneg_left (PairCharge.total_le V U) hn
  have hg := mul_le_mul_of_nonneg_left ha hn
  rw [← allowance_step i]
  linarith only [hh,hg]

private theorem action_finest (j : ℕ) (V : Field n) (ω : History n j) :
    totalAction (scaleIndex n (j+1)) (finestField n j ω) ≤ historyAction n j 4 (V,ω) := by
  induction j with
  | zero => exact action_le_classicalAction (by norm_num : (0:ℝ) ≤ 4) V ω
  | succ j ih =>
    rw [historyAction_succ]
    exact le_trans (action_le_classicalAction (by norm_num : (0:ℝ) ≤ 4)
      (finestField n j ω.2) ω.1) (by linarith only [ih ω.2])

theorem ledger_bound (hβ : 0 ≤ β) : ∀ (j i : ℕ) (W : Pair (scaleIndex n (j+1)))
    (V : Field n) (ω : History n j),
    |ledger n P β j i W (V,ω)| ≤ allowance i * β * historyAction n j 4 (V,ω) := by
  intro j
  induction j with
  | zero =>
    intro i W V ω
    refine ((W.block β).debit_bound P β (i+1) hβ V).trans ?_
    change allowance (i+1) * β * totalAction n V ≤ allowance i * β * classicalAction 4 V ω
    have ha := mul_nonneg (mul_nonneg (allowance_pos (i+1)).le hβ)
      (totalAction_nonneg n V)
    linarith only [ha,scale_budget β hβ i V ω le_rfl]
  | succ j ih =>
    intro i W V ω
    rw [historyAction_succ]
    refine (abs_add_le _ _).trans ((add_le_add
      ((W.block β).debit_bound P β (i+1) hβ (finestField n j ω.2))
      (ih (i+1) ((W.block β).change P β (i+1)) V ω.2)).trans ?_)
    exact scale_budget β hβ i _ _ (action_finest n j V ω.2)

/-- The measured changes are deterministic functions of the preceding
densities. Integration against the full, normalized history equals the
iterated change of law. -/
theorem joint : ∀ (j i : ℕ) (W : Pair (scaleIndex n (j+1))) (V : Field n),
    (∫ ω : History n j, W.current.weight (finestField n j ω) *
        historyKernel n (4*β) j (V,ω) * Real.exp (ledger n P β j i W (V,ω))
          ∂historyMeasure n j) =
      (run n P β (j+1) i W).current.weight V := by
  intro j
  induction j with
  | zero =>
    intro i W V
    change (∫ U : Field (doubleIndex n), W.current.weight U * density n (4*β) (V,U) *
        Real.exp ((W.block β).debit P β (i+1) V)) = _
    rw [integral_mul_const]
    rfl
  | succ j ih =>
    intro i W V
    let m := scaleIndex n (j+1)
    let Z : Pair m := W.block β
    let D := Z.debit P β (i+1)
    let E := ledger n P β j (i+1) (Z.change P β (i+1))
    let A (p : Field (doubleIndex m) × History n j) :=
      W.current.weight p.1 *
        (density m (4*β) (finestField n j p.2,p.1) * historyKernel n (4*β) j (V,p.2)) *
        Real.exp (D (finestField n j p.2) + E (V,p.2))
    have hc : Continuous A := by
      exact ((W.current.weight.continuous.comp continuous_fst).mul
        (((density m (4*β)).continuous.comp
          (((continuous_finestField n j).comp continuous_snd).prodMk continuous_fst)).mul
          ((historyKernel n (4*β) j).continuous.comp
            (continuous_const.prodMk continuous_snd)))).mul
        (((D.continuous.comp ((continuous_finestField n j).comp continuous_snd)).add
          (E.continuous.comp (continuous_const.prodMk continuous_snd))).rexp)
    change (∫ p, A p ∂((volume : Measure (Field (doubleIndex m))).prod
      (historyMeasure n j))) = (run n P β (j+1) (i+1) (Z.change P β (i+1))).current.weight V
    rw [integral_prod_symm _ (integrable_continuous_fun _ hc),← ih]
    apply integral_congr_ae
    filter_upwards [] with ω
    have he : (fun U => A (U,ω)) = fun U =>
        W.current.weight U * density m (4*β) (finestField n j ω,U) *
        (Real.exp (D (finestField n j ω)) * historyKernel n (4*β) j (V,ω) *
          Real.exp (E (V,ω))) := by
      funext U
      dsimp only [A]
      rw [Real.exp_add]
      ring
    rw [he]
    erw [integral_mul_const]
    rw [← mul_assoc,← mul_assoc]
    rfl

/-- The first intervention is the existing collective Wilson change. -/
def start (f : First n) (z : ℝ) : Pair (doubleIndex n) where
  reference := ⟨f.prior 0, f.prior_pos 0, f.prior_gauge 0⟩
  current := ⟨f.prior z, f.prior_pos z, f.prior_gauge z⟩

theorem first_reserve (f : First n) (hf : f.Valid) {z : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1)
    (V : Field (doubleIndex n)) (U : Field (doubleIndex (doubleIndex n))) :
    z*f.debit V ≤ 0.99999 * f.β * classicalAction 4 V U := by
  have hd := restored_cover f.β f.incoming univ f.box (fun _ => f.share)
    hf.1 hf.2 f.marked V U
  have hr : 0 ≤ retained f.β f.incoming univ f.box (fun _ => f.share) f.marked V := by
    simp only [retained,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul]
    exact sum_nonneg fun x hx => mul_nonneg (hf.2.nonneg x hx)
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 21/20) (le_max_right _ _))
  have hg : f.debit V ≤ 0.99999 * f.β * classicalAction 4 V U := by
    rw [First.debit,ContinuousMap.sub_apply]
    linarith only [hd,hr]
  have hn := (totalAction_nonneg _ U).trans
    (action_le_classicalAction (by norm_num : (0:ℝ) ≤ 4) V U)
  exact (mul_le_mul_of_nonneg_left hg hz.1).trans
    (mul_le_of_le_one_left (mul_nonneg (mul_nonneg (by norm_num) hf.1) hn) hz.2)

/-- The reference and modified densities at depth j+2 start at depth
one. The single history includes the underlying Wilson field U. -/
theorem shared_reserve (j : ℕ) (f : First (scaleIndex n j)) (hf : f.Valid)
    {z : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1) (V : Field n) (ω : History n j)
    (U : Field (scaleIndex n (j+2))) :
    z*f.debit (finestField n j ω) +
      |ledger n P f.β j 1 (start (scaleIndex n j) f z) (V,ω)| ≤
      0.9999905 * f.β * historyAction n (j+1) 4 (V,(U,ω)) := by
  have hh := ledger_bound n P f.β hf.1 j 1 (start (scaleIndex n j) f z) V ω
  have h₁ := first_reserve _ f hf hz (finestField n j ω) U
  have hs := PairCharge.total_le (finestField n j ω) U
  have he := action_finest n j V ω
  erw [historyAction_succ]
  norm_num [allowance] at hh
  dsimp only
  linarith! only [hh,h₁,mul_le_mul_of_nonneg_left hs hf.1,mul_le_mul_of_nonneg_left he hf.1]

end Mettapedia.QuantumTheory.YangMills.WilsonStationaryExtraction
