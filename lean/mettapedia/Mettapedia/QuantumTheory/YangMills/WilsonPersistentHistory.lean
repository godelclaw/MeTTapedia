import Mettapedia.QuantumTheory.YangMills.WilsonPersistentSource
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedRelativeEntropy
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# An obstruction to charging overlapping Wilson histories at every depth

The same local sign change can be applied on every eliminated lattice.
A convex combination of the ordinary and translated integrands gives a
lower bound on the exponential moment of the local plaquette sums. This
uses the actual posterior at every fixed retained field and includes the
cost of the mismatch at the last draw.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open MeasureTheory Finset
open scoped Classical Quaternion

namespace Mettapedia.QuantumTheory.YangMills.WilsonPersistentSource

open WilsonBlockElimination
open CompactTransferGap.IntegralKernel (integrable_continuous_fun)

section Translation

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- A translation gives a source lower bound even when its likelihood
cost grows linearly with the source observable itself. -/
theorem translated_moment {T : X → X} (hT : Continuous T) (ht : MeasurePreserving T μ μ)
    (W F : C(X,ℝ)) (hw : ∀ x, 0 < W x) {D K L η : ℝ} (hk : 0 ≤ K) (hη : 0 < η)
    (hcost : ∀ x, Real.log (W x) - Real.log (W (T x)) ≤ D + K * F x)
    (hsep : ∀ x, L ≤ F x + F (T x)) :
    Real.exp (η/(2*η+K) * (η*L-D)) ≤
      ∫ x, Real.exp (η * F x) ∂normalizedLaw μ W := by
  let a := (η+K)/(2*η+K)
  let b := η/(2*η+K)
  have hd : 0 < 2*η+K := by positivity
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  have hab : a+b = 1 := by unfold a b; rw [← add_div, div_eq_iff hd.ne']; ring
  have hbal : a*η = b*(K+η) := by unfold a b; ring
  let M : C(X,ℝ) := ⟨fun x => Real.exp (η * F x), by fun_prop⟩
  let g := fun x => W x * M x
  have hc : Continuous g := W.continuous.mul M.continuous
  have h (x : X) : Real.exp (b * (η*L-D)) * W x ≤ a * g x + b * g (T x) := by
    have hh := convexOn_exp.2 (Set.mem_univ (Real.log (W x) + η*F x))
      (Set.mem_univ (Real.log (W (T x)) + η*F (T x))) ha hb hab
    simp only [smul_eq_mul] at hh
    rw [Real.exp_add (Real.log (W x)), Real.exp_log (hw x),
      Real.exp_add (Real.log (W (T x))), Real.exp_log (hw (T x))] at hh
    refine le_trans ?_ hh
    rw [← Real.exp_log (hw x), ← Real.exp_add, Real.exp_le_exp, Real.log_exp]
    linarith only [mul_le_mul_of_nonneg_left (hcost x) hb,
      mul_le_mul_of_nonneg_left (hsep x) (mul_nonneg hb hη.le),
      congrArg (fun r => r * F x) hbal, congrArg (fun r => r * Real.log (W x)) hab]
  have hi := integrable_continuous_fun μ hc
  have hj : Integrable (fun x => g (T x)) μ := integrable_continuous_fun μ (hc.comp hT)
  have he := integral_mono ((integrable_continuous_fun μ W.continuous).const_mul _)
    ((hi.const_mul a).add (hj.const_mul b)) h
  have hmap : (∫ x, g (T x) ∂μ) = ∫ x, g x ∂μ := by
    rw [← integral_map ht.measurable.aemeasurable hc.aestronglyMeasurable, ht.map_eq]
  change (∫ x, Real.exp (b * (η*L-D)) * W x ∂μ) ≤
    ∫ x, a*g x + b*g (T x) ∂μ at he
  rw [integral_const_mul, integral_add (hi.const_mul a) (hj.const_mul b),
    integral_const_mul, integral_const_mul, hmap, ← add_mul, hab, one_mul] at he
  change _ ≤ ∫ x, M x ∂normalizedLaw μ W
  rw [integral_normalizedLaw _ _ hw, expectation, le_div_iff₀ (partition_pos μ W hw)]
  exact he

end Translation

open StrongCouplingCrossing WilsonDyadicGeometry
open SU2WilsonAveragedBlock SU2WilsonAveragedPaths SU2WilsonAveragedKernel
open SU2WilsonAveragedCenter SU2WilsonAveragedLaplace SU2WilsonAveragedRelativeEntropy
open WilsonPersistentDefect (flip)

/-- The index counts the draws before the last one. There are j+1
eliminated fields and at most 480 plaquette occurrences on each. -/
def tests (n : ℕ) : (j : ℕ) → C(History n j, ℝ)
  | 0 => patch n
  | j+1 => ⟨fun h => patch (scaleIndex n (j+1)) h.1 + tests n j h.2, by
      exact ((patch _).continuous.comp continuous_fst).add
        ((tests n j).continuous.comp continuous_snd)⟩

private abbrev changeSign (n j : ℕ) := historyMul n (fun k => shift (scaleIndex n k)) j

variable {n j : ℕ}

theorem separated (h : History n j) :
    8 * (j+1:ℝ) ≤ tests n j h + tests n j (changeSign n j h) := by
  induction j with
  | zero =>
    rw [Nat.cast_zero, zero_add, mul_one]
    exact two_patches (n := n) h
  | succ j ih =>
    change _ ≤ patch (scaleIndex n (j+1)) h.1 + tests n j h.2 +
      (patch (scaleIndex n (j+1)) (h.1 * flip (scaleIndex n (j+2))) + tests n j (changeSign n j h.2))
    rw [Nat.cast_succ]
    rw [add_add_add_comm, add_comm ((j:ℝ)+1) 1, mul_add, mul_one]
    exact add_le_add (two_patches (n := scaleIndex n (j+1)) h.1) (ih h.2)

theorem likelihood {s a : ℝ} (hs : 0 ≤ s) (ha : 0 < a) (hu : a ≤ 1) (V : Field n)
    (h : History n j) :
    Real.log (historyKernel n s j (V,h)) -
      Real.log (historyKernel n s j (V * flip n, changeSign n j h)) ≤
    8 * (j+1:ℝ) * (-(3/2) * Real.log a + s*a) + s*(1+a⁻¹)*tests n j h := by
  induction j with
  | zero =>
    rw [Nat.cast_zero, zero_add, mul_one]
    exact kernel hs ha hu h V
  | succ j ih =>
    let r := scaleIndex n (j+1)
    change Real.log (density r s (finestField n j h.2,h.1) *
        historyKernel n s j (V,h.2)) -
      Real.log (density r s (finestField n j (changeSign n j h.2),h.1 * flip (scaleIndex n (j+2))) *
        historyKernel n s j (V * flip n,changeSign n j h.2)) ≤
      _ + s*(1+a⁻¹)*(patch r h.1 + tests n j h.2)
    rw [Real.log_mul (density_pos _ _ _).ne' (historyKernel_pos _ _ _ _).ne',
      Real.log_mul (density_pos _ _ _).ne' (historyKernel_pos _ _ _ _).ne',
      show finestField n j (changeSign n j h.2) = finestField n j h.2 * flip r from
        finest_historyMul n (fun k => shift (scaleIndex n k)) j _, Nat.cast_succ]
    rw [add_sub_add_comm]
    refine le_trans (add_le_add (WilsonPersistentSource.kernel (n := r) hs ha hu
      h.1 (finestField n j h.2)) (ih h.2)) ?_
    exact le_of_eq (by ring)

private lemma last_link {β α : ℝ} (hb : 0 ≤ β) (hα : 0 ≤ α) (V : Field n)
    (h : History n j) :
    historyCost n j β α (V,h) - historyCost n j β α (V * flip n,h) ≤ 2*α*β := by
  let M := mean (n := n) (coarsestField n j h)
  let c : Link 4 n := (0,0)
  rw [← neg_sub, historyCost_difference, neg_neg]
  change α*β*(∑ l, (pairing ((V * WilsonPersistentDefect.flip n) l) (M l) - pairing (V l) (M l))) ≤ _
  rw [sum_eq_single c, show 2*α*β = α*β*2 by ring]
  · have hm : ‖M c‖ ≤ 1 := norm_mean_le _ _
    exact mul_le_mul_of_nonneg_left (by linarith only [hm,
      (abs_le.mp (abs_pairing_le ((V * WilsonPersistentDefect.flip n) c) (M c))).2,
      (abs_le.mp (abs_pairing_le (V c) (M c))).1]) (by positivity)
  · intro l _ hl
    have hh : ¬(l.1 = 0 ∧ l.2 = 0) := fun he => hl (Prod.ext he.1 he.2)
    simp [WilsonPersistentDefect.flip, hh]
  · simp

theorem shift_price {β α a : ℝ} (hb : 0 ≤ β) (hα : 0 ≤ α) (ha : 0 < a) (hu : a ≤ 1)
    (V : Field n) (h : History n j) :
    Real.log (historyWeight n j β α V h) -
        Real.log (historyWeight n j β α V (changeSign n j h)) ≤
      ((12+2*α)*β + 8*(j+1:ℝ)*(-(3/2)*Real.log a + α*β*a)) +
        α*(1+a⁻¹)*(β * tests n j h) := by
  have hh := last_link hb hα V (changeSign n j h)
  have he : finestField n j (changeSign n j h) =
      finestField n j h * flip (scaleIndex n (j+1)) :=
    finest_historyMul n (fun k => shift (scaleIndex n k)) j h
  simp only [historyWeight, ContinuousMap.coe_mk, Real.log_exp,
    historyCost, he] at hh ⊢
  linarith only [hh, likelihood (mul_nonneg hα hb) ha hu V h,
    mul_le_mul_of_nonneg_left (original (finestField n j h)) hb]

/-- Lower bound with an arbitrary comparison radius. All normalizations
are those of the history conditional on the specified last field. -/
theorem conditional {β α a η : ℝ} (hb : 0 ≤ β) (hα : 0 ≤ α)
    (ha : 0 < a) (hu : a ≤ 1) (hη : 0 < η) (V : Field n) (j : ℕ) :
    Real.exp (η/(2*η+α*(1+a⁻¹)) * (η*(β*(8*(j+1:ℝ))) -
      ((12+2*α)*β + 8*(j+1:ℝ)*(-(3/2)*Real.log a + α*β*a)))) ≤
        ∫ h, Real.exp (η * (β * tests n j h)) ∂historyLaw n j β α V := by
  refine translated_moment
    (continuous_historyMul n (fun k => shift (scaleIndex n k)) j)
    (historyMul_preserving n (fun k => shift (scaleIndex n k)) j)
    (historyWeight n j β α V) (β • tests n j)
    (historyWeight_pos _ _ _ _ _) (by positivity) hη
    (shift_price hb hα ha hu V) ?_
  intro h
  change _ ≤ β * tests n j h + β * tests n j (changeSign n j h)
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (separated h) hb

/-- For every positive tilt one obtains a strictly positive rate
per unit of coupling and draw. The depth and coupling thresholds are
independent of one another, the last volume and the retained field. -/
theorem persistent_rate {α η : ℝ} (hα : 0 ≤ α) (hη : 0 < η) :
    ∃ c : ℝ, 0 < c ∧ ∃ N B : ℝ, ∀ {β : ℝ}, B ≤ β → ∀ {j : ℕ}, N ≤ (j+1:ℝ) →
      ∀ {n : ℕ} (V : Field n),
        Real.exp (c * β * (j+1:ℝ)) ≤
          ∫ h, Real.exp (η * (β * tests n j h)) ∂historyLaw n j β α V := by
  let a := min 1 (η/(2*(1+α)))
  have ha : 0 < a := by unfold a; positivity
  have hu : a ≤ 1 := min_le_left ..
  have hsmall : α*a ≤ η/2 := by
    have hh := (le_div_iff₀ (by positivity : 0 < 2*(1+α))).mp
      (show a ≤ η/(2*(1+α)) from min_le_right ..)
    linarith
  let b := η/(2*η+α*(1+a⁻¹))
  have hb : 0 < b := by unfold b; positivity
  refine ⟨b*(2*η), by positivity, (12+2*α)/η, -(12*Real.log a)/η,
    fun {β} hB {j} hN {n} V => ?_⟩
  have h₀ : 0 ≤ β := le_trans (div_nonneg
    (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (by norm_num)
      (Real.log_nonpos ha.le hu))) hη.le) hB
  have hj : 0 ≤ (j+1:ℝ) := by positivity
  refine le_trans (Real.exp_le_exp.mpr ?_) (conditional h₀ hα ha hu hη V j)
  rw [mul_assoc b, mul_assoc b]
  apply mul_le_mul_of_nonneg_left _ hb.le
  linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hη).mp hB) hj,
    mul_le_mul_of_nonneg_right ((div_le_iff₀ hη).mp hN) h₀,
    mul_le_mul_of_nonneg_right hsmall (mul_nonneg h₀ hj)]

/-- No fixed log price per level can hold for these local plaquette
lists over the weak-coupling tail, even along simultaneous limits. -/
theorem exceeds {α η : ℝ} (hα : 0 ≤ α) (hη : 0 < η) (C : ℝ) :
    ∃ N B : ℝ, ∀ {β : ℝ}, B ≤ β → ∀ {j : ℕ}, N ≤ (j+1:ℝ) → ∀ {n : ℕ} (V : Field n),
      Real.exp (C * (j+1:ℝ)) <
        ∫ h, Real.exp (η * (β * tests n j h)) ∂historyLaw n j β α V := by
  obtain ⟨c,hc,N,B,h⟩ := persistent_rate hα hη
  refine ⟨N, max B (C/c+1), fun {β} hB {j} hN {n} V => ?_⟩
  have ht := lt_of_lt_of_le (lt_add_one (C/c)) ((max_le_iff.mp hB).2)
  have he : C < c*β := by rw [mul_comm]; exact (div_lt_iff₀ hc).mp ht
  exact lt_of_lt_of_le (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right he (by positivity)))
    (h (max_le_iff.mp hB).1 hN V)

end Mettapedia.QuantumTheory.YangMills.WilsonPersistentSource
