import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedGauge
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedChain
import Mettapedia.QuantumTheory.YangMills.WilsonBulkResponse
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedClassical

/-!
# Collective large fields in the averaged Wilson integral

A change is charged to nonnegative local pieces of the classical
energy. Each piece has a separate budget. When a budget is exceeded,
only the positive part of the changes using that piece is reduced.
In particular the correction vanishes identically on triples if each
individual fraction is at most a third of the budget.

The application uses the actual Wilson plaquettes and averaged link
penalties. A comparison of the one-face change with a finite box
energy is an explicit analytic hypothesis.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Finset MeasureTheory
open scoped Classical Quaternion
namespace Mettapedia.QuantumTheory.YangMills.WilsonCollectiveResponse

open StrongCouplingCrossing (Plaquette Link)
open WilsonDyadicGeometry SU2WilsonBlockPilot
open SU2WilsonAveragedBlock SU2WilsonAveragedKernel SU2WilsonAveragedPaths
open SU2WilsonAveragedClassical WilsonSignedPatch WilsonRadialResponse
open WilsonConnectedResponse
open SU2WilsonAssembly.ScaleTwo (plaquetteAction plaquetteAction_apply)
open CompactTransferGap.IntegralKernel (integrable_continuous_fun)

section Allocation

variable {ι κ : Type*} [DecidableEq κ]

/-- Every energy term counts just the faces using it. -/
def load (S : Finset ι) (box : ι → Finset κ) (u : ι → ℝ) (q : κ) :=
  ∑ p ∈ S with q ∈ box p, u p

/-- Denominator for proportional reduction of a positive change. -/
def demand (b : ℝ) (S : Finset ι) (box : ι → Finset κ) (u : ι → ℝ) (p : ι) : ℝ :=
  (insert b ((box p).image (load S box u))).sup' (insert_nonempty _ _) id

def fraction (b : ℝ) (S : Finset ι) (box : ι → Finset κ) (u : ι → ℝ) (p : ι) :=
  b / demand b S box u p

/-- The subtracted term stays in the action. -/
def adjusted (b : ℝ) (S : Finset ι) (box : ι → Finset κ) (u R : ι → ℝ) (p : ι) :=
  R p - (1 - fraction b S box u p) * max (R p) 0

variable (b : ℝ) (S : Finset ι) (box : ι → Finset κ) (u R : ι → ℝ)

lemma base_le_demand (p : ι) : b ≤ demand b S box u p :=
  le_sup' id (mem_insert_self _ _)

lemma load_le_demand {p : ι} {q : κ} (h : q ∈ box p) :
    load S box u q ≤ demand b S box u p :=
  le_sup' id (show load S box u q ∈ insert b ((box p).image (load S box u)) from mem_insert_of_mem (mem_image_of_mem _ h))

lemma fraction_mem (hb : 0 < b) (p : ι) :
    fraction b S box u p ∈ Set.Ioc (0:ℝ) 1 :=
  ⟨div_pos hb (hb.trans_le (base_le_demand b S box u p)),
   (div_le_one (hb.trans_le (base_le_demand b S box u p))).mpr
     (base_le_demand b S box u p)⟩

lemma unchanged (hb : 0 < b) (p : ι) (h : ∀ q ∈ box p, load S box u q ≤ b) :
    adjusted b S box u R p = R p := by
  have he : demand b S box u p = b := by
    refine le_antisymm ?_ (base_le_demand b S box u p)
    apply (sup'_le_iff _ _).mpr
    intro x hx
    rcases mem_insert.mp hx with rfl|hx
    · exact le_rfl
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hx
    exact h q hq
  simp [adjusted, fraction, he, hb.ne']

lemma retained_nonneg (hb : 0 < b) (p : ι) :
    0 ≤ R p - adjusted b S box u R p := by
  have hf := (fraction_mem b S box u hb p).2
  rw [adjusted, sub_sub_cancel]
  exact mul_nonneg (sub_nonneg.mpr hf) (le_max_right _ _)

/-- The same argument applies to arbitrarily many changes when
the boxes cover each individual energy term at most three times. -/
theorem sparse_exact (hb : 0 < b) (h : ∀ i ∈ S, u i ≤ b/3)
    (p : ι) (hs : ∀ q ∈ box p, (S.filter fun i => q ∈ box i).card ≤ 3) :
    adjusted b S box u R p = R p := by
  apply unchanged b S box u R hb p
  intro q hq
  have hc : ((S.filter fun i => q ∈ box i).card : ℝ) ≤ 3 := by exact_mod_cast hs q hq
  refine le_trans (sum_le_sum (s := S.filter fun i => q ∈ box i)
    (fun i hi => h i (mem_filter.mp hi).1)) ?_
  rw [sum_const, nsmul_eq_mul]
  nlinarith

theorem triple_exact (hb : 0 < b) (h : ∀ i ∈ S, u i ≤ b/3) (hc : S.card ≤ 3)
    (p : ι) : adjusted b S box u R p = R p :=
  sparse_exact b S box u R hb h p fun _ _ => (card_filter_le _ _).trans hc

/-- Charging the signed response after reduction uses at most
the same budget on every individual energy term. -/
theorem fraction_load (hb : 0 < b) (hu : ∀ i ∈ S, 0 ≤ u i) (q : κ) :
    load S box (fun i => fraction b S box u i * u i) q ≤ b := by
  let L := load S box u q
  have hL : 0 ≤ L := sum_nonneg fun i hi => hu i (mem_filter.mp hi).1
  by_cases hz : 0 < L
  · have hc (i) (hi : i ∈ S.filter fun p => q ∈ box p) :
        fraction b S box u i * u i ≤ b/L * u i := by
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left hb.le hz (load_le_demand b S box u (mem_filter.mp hi).2))
        (hu _ (mem_filter.mp hi).1)
    refine (sum_le_sum hc).trans ?_
    rw [← mul_sum]
    exact (div_mul_cancel₀ b hz.ne').le
  · refine le_trans ?_ ((le_of_not_gt hz).trans hb.le)
    exact sum_le_sum fun i hi => mul_le_of_le_one_left (hu i (mem_filter.mp hi).1)
      (fraction_mem b S box u hb i).2

/-- If the budget at one face changes its price, there are four large
users of the same item. The total price of all small users together
fits in the slack. -/
theorem four_large (hb : 0 < b) (large : ι → Prop) [DecidablePred large]
    (c : ℝ) (hc : 0 ≤ c) (h : ∀ i ∈ S, u i ≤ c)
    (small : ∀ q, ∑ i ∈ S with q ∈ box i ∧ ¬ large i, u i ≤ b - 3*c)
    {p : ι} (hp : adjusted b S box u R p ≠ R p) :
    ∃ q ∈ box p, 4 ≤ (S.filter fun i => q ∈ box i ∧ large i).card := by
  by_contra! hno
  apply hp
  apply unchanged b S box u R hb p
  intro q hq
  let T := S.filter fun i => q ∈ box i
  have hn : ((S.filter fun i => q ∈ box i ∧ large i).card : ℝ) ≤ 3 := by
    exact_mod_cast Nat.le_of_lt_succ (hno q hq)
  have he : ∑ i ∈ S with q ∈ box i ∧ large i, u i ≤ 3*c := by
    refine le_trans (sum_le_sum (g := fun _ => c) (fun i hi => h i (mem_filter.mp hi).1)) ?_
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hn hc
  change ∑ i ∈ T, u i ≤ b
  rw [← sum_filter_add_sum_filter_not T large]
  simp only [T, filter_filter]
  linarith only [he,small q]

/-- Every subset used in the inversion has at most the original
incidence. This statement allows distant families of arbitrary size. -/
theorem sparse_subsets (hb : 0 < b) (h : ∀ i ∈ S, u i ≤ b/3)
    (hs : ∀ q, (S.filter fun i => q ∈ box i).card ≤ 3)
    {A : Finset ι} (hA : A ⊆ S) (p : ι) :
    adjusted b A box u R p = R p :=
  sparse_exact b A box u R hb (fun i hi => h i (hA hi)) p
    fun q _ => (card_le_card (filter_subset_filter _ hA)).trans (hs q)

/-- Each summand defining the retained action has support on the
star of its own box, including its center. -/
def retainedAt [DecidableEq ι] (p : ι) :=
  if p ∈ S then R p - adjusted b S box u R p else 0

theorem connected_retainedAt [DecidableEq ι] (p i : ι)
    (hi : i ∈ S) (hne : p ≠ i) (hd : Disjoint (box p) (box i)) :
    connected (fun A => retainedAt b A box u R p) S = 0 := by
  have ha (A : Finset ι) : retainedAt b (insert i A) box u R p = retainedAt b A box u R p := by
    have him : (box p).image (load (insert i A) box u) = (box p).image (load A box u) := by
      apply image_congr
      intro q hq
      have hn : q ∉ box i := disjoint_left.mp hd hq
      simp [load, filter_insert, hn]
    simp [retainedAt,hne,adjusted,fraction,demand,him]
  rw [← insert_erase hi, connected_insert _ (notMem_erase i S)]
  simp [connected, ha]

variable [Fintype κ]

theorem weighted_sum (a : ι → ℝ) (E : κ → ℝ) :
    ∑ i ∈ S, a i * (∑ q ∈ box i, E q) = ∑ q, load S box a q * E q := by
  simp only [load, sum_filter, sum_mul, ite_mul, zero_mul, mul_sum]
  rw [sum_comm (s := (univ : Finset κ))]
  exact sum_congr rfl fun i _ => by rw [← sum_filter, filter_mem_eq_inter, univ_inter]

theorem allocation_bound (hb : 0 < b) (hu : ∀ i ∈ S, 0 ≤ u i)
    (E : κ → ℝ) (he : ∀ q, 0 ≤ E q)
    (h : ∀ p ∈ S, R p ≤ u p * ∑ q ∈ box p, E q)
    {z : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1) :
    z * ∑ p ∈ S, adjusted b S box u R p ≤ b * ∑ q, E q := by
  let a := fun i => fraction b S box u i * u i
  have ht (i : ι) (hi : i ∈ S) :
      adjusted b S box u R i ≤ a i * ∑ q ∈ box i, E q := by
    have hf := fraction_mem b S box u hb i
    unfold adjusted a
    rw [mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (h i hi) hf.1.le)
    nlinarith only [mul_nonneg (sub_nonneg.mpr hf.2)
      (sub_nonneg.mpr (le_max_left (R i) 0))]
  have hn := mul_nonneg hb.le (sum_nonneg (s := univ) (fun q _ => he q))
  refine (mul_le_mul_of_nonneg_left ((sum_le_sum ht).trans ?_) hz.1).trans
    (mul_le_of_le_one_left hn hz.2)
  rw [weighted_sum S box a E, mul_sum]
  exact sum_le_sum fun q _ =>
    mul_le_mul_of_nonneg_right (fraction_load b S box u hb hu q) (he q)

end Allocation

section Wilson

variable {n : ℕ}

/-- A fine plaquette or one of the first kernel penalties. -/
abbrev Item (n : ℕ) := Plaquette 4 (doubleIndex n) ⊕ Link 4 n

def energy (V : Field n) (U : Field (doubleIndex n)) : Item n → ℝ
  | .inl p => plaquetteAction p U
  | .inr l => 4 * (‖mean U l‖ - pairing (V l) (mean U l))

theorem energy_nonneg (V : Field n) (U : Field (doubleIndex n)) (q : Item n) :
    0 ≤ energy V U q := by
  cases q with
  | inl p =>
    rw [energy, plaquetteAction_apply]
    exact (SU2WilsonBlockIntegration.potential_bounds _).1
  | inr l =>
    exact mul_nonneg (by norm_num : (0:ℝ) ≤ 4)
      (sub_nonneg.mpr (abs_le.mp (abs_pairing_le (V l) (mean U l))).2)

theorem sum_energy (V : Field n) (U : Field (doubleIndex n)) :
    ∑ q, energy V U q = classicalAction 4 V U := by
  rw [Fintype.sum_sum_type]
  simp only [energy, classicalAction, softPenalty, mul_sum,
    SU2WilsonAssembly.ScaleTwo.totalAction, ContinuousMap.sum_apply]

/-- Logarithm of the product of reference peaks. -/
def peaks (n : ℕ) (β : ℝ) :=
  (Fintype.card (Link 4 n) : ℝ) * Real.log (rho (4 * β) (1:ℍ) 1)

/-- The corrected change uses the original face coordinates, including
the unmodified negative part. -/
def change (b β : ℝ) (S : Finset (Plaquette 4 n)) (box : Plaquette 4 n → Finset (Item n))
    (u : Plaquette 4 n → ℝ) (R : Plaquette 4 n → C(ℝ,ℝ)) (V : Field n) :=
  ∑ p ∈ S, adjusted b S box u (fun i => R i (β * plaquetteAction i V)) p

/-- The density comparison keeps the field-dependent normalizers,
including links on which the average vanishes. -/
theorem joint_log_bound {β b z : ℝ} (hb : 0 < b) (hβ : 0 ≤ β) (hz : z ∈ Set.Icc (0:ℝ) 1)
    (S : Finset (Plaquette 4 n)) (box : Plaquette 4 n → Finset (Item n))
    (u : Plaquette 4 n → ℝ) (R : Plaquette 4 n → C(ℝ,ℝ))
    (V : Field n) (U : Field (doubleIndex n)) (hu : ∀ i ∈ S, 0 ≤ u i)
    (localBound : ∀ i ∈ S, R i (β * plaquetteAction i V) ≤
      u i * (β * ∑ q ∈ box i, energy V U q)) :
    Real.log (wilsonDensity n β U * density n (4 * β) (V,U)) +
      z * change b β S box u R V ≤
      peaks n β - (1 - b) * β * classicalAction 4 V U := by
  have ha := allocation_bound b S box u (fun i => R i (β * plaquetteAction i V))
    hb hu (fun q => β * energy V U q) (fun q => mul_nonneg hβ (energy_nonneg _ _ q))
    (by simpa only [← mul_sum] using localBound) hz
  rw [← mul_sum, sum_energy] at ha
  have hc := jointCost_ge_classicalAction hβ (by norm_num : (0:ℝ) ≤ 4) V U
  rw [jointCost_eq_log_density] at hc
  unfold peaks change
  linarith only [ha,hc]

theorem generated_bound {β b z L : ℝ} (hb : 0 < b) (hb' : b ≤ 1) (hβ : 0 ≤ β)
    (hz : z ∈ Set.Icc (0:ℝ) 1) (S : Finset (Plaquette 4 n))
    (box : Plaquette 4 n → Finset (Item n)) (u : Plaquette 4 n → ℝ)
    (R : Plaquette 4 n → C(ℝ,ℝ)) (V : Field n) (hu : ∀ i ∈ S, 0 ≤ u i)
    (localBound : ∀ U, ∀ i ∈ S, R i (β * plaquetteAction i V) ≤
      u i * (β * ∑ q ∈ box i, energy V U q))
    (hL : ∀ U, L ≤ classicalAction 4 V U) :
    coupledDensity n 4 β V * Real.exp (z * change b β S box u R V) ≤
      Real.exp (peaks n β - (1-b) * β * L) := by
  change (∫ U, wilsonDensity n β U * density n (4*β) (V,U)) * _ ≤ _
  rw [← integral_mul_const]
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun U =>
    (mul_pos (mul_pos (wilsonDensity_pos n β U) (density_pos n (4*β) (V,U)))
      (Real.exp_pos _)).le) (integrable_const (Real.exp (peaks n β - (1-b) * β * L))) ?_).trans ?_
  case refine_2 => simp
  filter_upwards with U
  have ha := joint_log_bound hb hβ hz S box u R V U hu (localBound U)
  have he := mul_le_mul_of_nonneg_left (hL U) (mul_nonneg (sub_nonneg.mpr hb') hβ)
  have hp := mul_pos (wilsonDensity_pos n β U) (density_pos n (4*β) (V,U))
  exact (by rw [Real.exp_add,Real.exp_log hp] :
    wilsonDensity n β U * density n (4*β) (V,U) * Real.exp (z * change b β S box u R V) =
      Real.exp (Real.log (wilsonDensity n β U * density n (4*β) (V,U)) +
        z * change b β S box u R V)).le.trans (Real.exp_le_exp.mpr (by linarith))

end Wilson

section Trial

/-- Per affected middle face for the one-versus-three staggered field.
The argument is the sine of the fine angle difference. -/
def staggeredCost (s : ℝ) :=
  8*s^2 + 4*(4 - Real.sqrt (10 + 6*s))/3

theorem staggered_clearance :
    staggeredCost (1/13) < 10681/10000 ∧
    (10681/10000 : ℝ) < 4 - 2*Real.sqrt 2 := by
  constructor
  · have h : (3234429/1000000 : ℝ) < Real.sqrt (10+6*(1/13)) := by
      apply Real.lt_sqrt_of_sq_lt
      norm_num
    unfold staggeredCost
    linarith
  · nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

/-- Strict stationarity test. Both the constrained minimum and
the polynomial allowance enter before any volume limit. -/
theorem staggered_test {a P : ℝ} (ha : 366091/100000 ≤ a)
    (hp : P ≤ 259281/100000) : staggeredCost (1/13) < a - P := by
  linarith only [staggered_clearance.1,ha,hp]

end Trial

section Laws

variable {n : ℕ}

lemma continuous_demand {ι κ X : Type*} [DecidableEq κ] [TopologicalSpace X]
    (b : ℝ) (S : Finset ι) (box : ι → Finset κ)
    (u : ι → C(X,ℝ)) (p : ι) :
    Continuous (fun x => demand b S box (fun i => u i x) p) := by
  by_cases hn : (box p).Nonempty
  · have eq (x : X) : demand b S box (fun i => u i x) p =
        max b ((box p).sup' hn (fun q => load S box (fun i => u i x) q)) := by
      unfold demand
      rw [sup'_insert (hn.image _),sup'_image]
      rfl
    simp_rw [eq]
    refine continuous_const.max (Continuous.finset_sup'_apply
      (f := fun q x => load S box (fun i => u i x) q) hn ?_)
    exact fun q _ => continuous_finsetSum _ (fun i _ => (u i).continuous)
  · simp [demand, not_nonempty_iff_eq_empty.mp hn, continuous_const]

variable (b β z : ℝ) (S : Finset (Face n))
    (box : Face n → Finset (Item (doubleIndex n)))
    (u : Face n → C(Field (doubleIndex n),ℝ)) (R : Face n → C(ℝ,ℝ))

/-- The factor on the middle field can depend on the entire selected
family. No marginal factorization is used. -/
def tilt (hb : 0 < b) : C(Field (doubleIndex n),ℝ) where
  toFun V := Real.exp (z * change b β S box (fun i => u i V) R V)
  continuous_toFun := by
    refine Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum S ?_))
    intro p _
    have hf : Continuous (fun V => fraction b S box (fun i => u i V) p) :=
      continuous_const.div (continuous_demand b S box u p)
        (fun V => (hb.trans_le (base_le_demand b S box (fun i => u i V) p)).ne')
    have hr := (R p).continuous.comp (coordinate β p).continuous
    exact hr.sub ((continuous_const.sub hf).mul (hr.max continuous_const))

open WilsonBlockElimination (expectation)

def price (hb : 0 < b) (V : Field n) :=
  expectation volume (posterior β V) (tilt b β z S box u R hb)

theorem price_eq (hb : 0 < b) (V : Field n) :
    let W := coupledDensity (doubleIndex n) 4 β
    price b β z S box u R hb V =
      coarseDensity n (4*β) (W * tilt b β z S box u R hb) V / coarseDensity n (4*β) W V := by
  intro W
  apply congrArg (· / coarseDensity n (4*β) W V)
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro U
  change W U * density n (4*β) (V,U) * tilt b β z S box u R hb U =
    W U * tilt b β z S box u R hb U * density n (4*β) (V,U)
  ring

/-- On a sparse family all inverted coefficients are exactly those
of the original full change, with the original denominator. -/
theorem connected_sparse (hb : 0 < b) (V : Field n)
    (hu : ∀ U, ∀ i ∈ S, u i U ≤ b/3)
    (hs : ∀ q, (S.filter fun i => q ∈ box i).card ≤ 3) :
    connected (fun A => -Real.log (price b β z A box u R hb V)) S =
    connected (fun A => -Real.log (partition β z V R A)) S := by
  apply sum_congr rfl
  intro A hA
  have he : tilt b β z A box u R hb = multiplier β z R A := by
    ext U
    change Real.exp (z * change b β A box (fun i => u i U) R U) = _
    unfold change
    apply congrArg (fun x : ℝ => Real.exp (z * x))
    apply sum_congr rfl
    intro p _
    apply sparse_subsets b S box (fun i => u i U) _ hb (hu U) _ (mem_powerset.mp hA)
    intro q
    convert hs q using 4
  dsimp only [price,partition]
  rw [he]

end Laws


section History

variable {n : ℕ}

lemma kernel_peak {β : ℝ} (hβ : 0 ≤ β) (V : Field n) (U : Field (doubleIndex n)) :
    density n (4*β) (V,U) ≤ Real.exp (peaks n β) := by
  have ha : 0 ≤ ∑ l, relativeKernelCost (4*β) (mean U l) (V l) :=
    sum_nonneg fun l _ =>
      (mul_nonneg (by positivity : 0 ≤ 4*β)
        (sub_nonneg.mpr (abs_le.mp (abs_pairing_le (V l) (mean U l))).2)).trans
        (relativeKernelCost_ge (by positivity) (norm_mean_le U l) (V l))
  rw [sum_relativeKernelCost_eq_log_density] at ha
  rw [← Real.log_le_log_iff (density_pos _ _ _) (Real.exp_pos _),Real.log_exp]
  unfold peaks
  linarith only [ha]

lemma step_difference (β : ℝ) (W W' : C(Field (doubleIndex n),ℝ)) (V : Field n) :
    |coarseDensity n (4*β) W V - coarseDensity n (4*β) W' V| ≤
      coarseDensity n (4*β) |W-W'| V := by
  let K := fun U => density n (4*β) (V,U)
  have hc : Continuous K := by unfold K; fun_prop
  have hw (F : C(Field (doubleIndex n),ℝ)) :
      Integrable (fun U => F U * K U) volume :=
    integrable_continuous_fun _ (F.continuous.mul hc)
  change |(∫ U, W U * K U) - ∫ U, W' U * K U| ≤ ∫ U, |W U-W' U| * K U
  rw [← integral_sub (hw W) (hw W')]
  refine abs_integral_le_integral_abs.trans (le_of_eq ?_)
  apply integral_congr_ae
  filter_upwards with U
  rw [← sub_mul, abs_mul, abs_of_pos (show 0 < K U from density_pos _ _ _)]

/-- Propagating an absolute integral through the normalized kernels
costs just the peak at the final level. The estimate permits signed
densities in either argument. -/
theorem history_difference {β : ℝ} (hβ : 0 ≤ β) (V : Field n)
    (j : ℕ) (W W' : C(Field (scaleIndex n (j+1)),ℝ)) :
    |SU2WilsonAveragedChain.density n (4*β) (j+1) W V -
     SU2WilsonAveragedChain.density n (4*β) (j+1) W' V| ≤
      (∫ U, |W U-W' U|) * Real.exp (peaks n β) := by
  induction j with
  | zero =>
    refine (step_difference β W W' V).trans ?_
    change (∫ U, |W U-W' U| * density n (4*β) (V,U)) ≤ _
    rw [← integral_mul_const]
    apply integral_mono_of_nonneg
    · filter_upwards with U
      exact mul_nonneg (abs_nonneg _) (density_pos _ _ _).le
    · exact (integrable_continuous_fun _ ((W.continuous.sub W'.continuous).abs)).mul_const _
    · filter_upwards with U
      exact mul_le_mul_of_nonneg_left (kernel_peak hβ _ _) (abs_nonneg _)
  | succ j ih =>
    let k := scaleIndex n (j+1)
    refine (ih (coarseDensity k (4*β) W) (coarseDensity k (4*β) W')).trans ?_
    apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
    change _ ≤ ∫ U, |W-W'| U
    refine le_trans ?_ (partition_coarse k (4*β) |W-W'|).le
    refine integral_mono_of_nonneg ?_ (integrable_continuous_fun _
      (coarseDensity k (4*β) |W-W'|).continuous) ?_
    · filter_upwards with U using abs_nonneg _
    · filter_upwards with U using step_difference β W W' U

end History


section HistoryChange

variable {n : ℕ}

/-- A retained insertion can be unbounded in the coupling. Only the
product with the changed density needs to be small. -/
theorem history_on_product {β b L : ℝ} (hβ : 0 ≤ β) (V : Field n) (j : ℕ)
    (W J : C(Field (doubleIndex (scaleIndex n j)),ℝ))
    (hw : ∀ X, |W X| * |J X| ≤ Real.exp
      (peaks (doubleIndex (scaleIndex n j)) β - (1-b) * β * L)) :
    let Q := W * (1-J)
    |SU2WilsonAveragedChain.density n (4*β) (j+1) W V -
     SU2WilsonAveragedChain.density n (4*β) (j+1) Q V| ≤
      Real.exp (peaks (doubleIndex (scaleIndex n j)) β + peaks n β - (1-b) * β * L) := by
  intro Q
  let a := peaks (doubleIndex (scaleIndex n j)) β - (1-b) * β * L
  have ha (X : Field (doubleIndex (scaleIndex n j))) :
      |W X - Q X| ≤ Real.exp a := by
    have hc : W X - Q X = W X * J X := by
      simp only [Q, ContinuousMap.mul_apply, ContinuousMap.sub_apply, ContinuousMap.one_apply]
      ring
    rw [hc,abs_mul]
    exact hw X
  have he : ∫ X, |W X - Q X| ≤ Real.exp a := by
    refine le_trans (integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun _ => abs_nonneg _)
      (integrable_const (Real.exp a)) (Filter.Eventually.of_forall ha)) ?_
    simp
  refine (history_difference hβ V j W Q).trans ?_
  refine (mul_le_mul_of_nonneg_right he (Real.exp_nonneg _)).trans ?_
  rw [← Real.exp_add]
  apply le_of_eq
  congr 1
  unfold a
  ring

/-- A common history estimate for a signed change supported on fields
where the initial density is bounded. -/
theorem history_on_support {β b L : ℝ} (hβ : 0 ≤ β) (V : Field n) (j : ℕ)
    (W J : C(Field (doubleIndex (scaleIndex n j)),ℝ)) (hJ : ∀ X, |J X| ≤ 1)
    (hw : ∀ X, J X ≠ 0 → |W X| ≤ Real.exp
      (peaks (doubleIndex (scaleIndex n j)) β - (1-b) * β * L)) :
    let Q := W * (1-J)
    |SU2WilsonAveragedChain.density n (4*β) (j+1) W V -
     SU2WilsonAveragedChain.density n (4*β) (j+1) Q V| ≤
      Real.exp (peaks (doubleIndex (scaleIndex n j)) β + peaks n β - (1-b) * β * L) := by
  refine history_on_product hβ V j W J ?_
  intro X
  by_cases hn : J X = 0
  · simpa [hn] using (Real.exp_pos (peaks (doubleIndex (scaleIndex n j)) β -
      (1-b) * β * L)).le
  exact (mul_le_of_le_one_right (abs_nonneg _) (hJ X)).trans (hw X hn)

/-- A change present only on costly fields remains small after any
positive number of further integrations. The hypothesis on the
difference may be checked directly on the middle field. -/
theorem history_localized {β b z L : ℝ} (hb : 0 < b) (hb' : b ≤ 1) (hβ : 0 ≤ β)
    (hz : z ∈ Set.Icc (0:ℝ) 1) (V : Field n) (j : ℕ)
    (S : Finset (Face (scaleIndex n j)))
    (box : Face (scaleIndex n j) → Finset (Item (doubleIndex (scaleIndex n j))))
    (u : Face (scaleIndex n j) → C(Field (doubleIndex (scaleIndex n j)),ℝ))
    (R : Face (scaleIndex n j) → C(ℝ,ℝ))
    (hu : ∀ X, ∀ i ∈ S, 0 ≤ u i X)
    (localBound : ∀ X : Field (doubleIndex (scaleIndex n j)), ∀ U, ∀ i ∈ S,
      R i (β * plaquetteAction i X) ≤ u i X * (β * ∑ q ∈ box i, energy X U q))
    (J : C(Field (doubleIndex (scaleIndex n j)),ℝ))
    (hJ : ∀ X, |J X| ≤ 1)
    (cost : ∀ X, J X ≠ 0 → ∀ U, L ≤ classicalAction 4 X U) :
    let W := coupledDensity (doubleIndex (scaleIndex n j)) 4 β *
      tilt b β z S box u R hb
    let Q := W * (1-J)
    |SU2WilsonAveragedChain.density n (4*β) (j+1) W V -
     SU2WilsonAveragedChain.density n (4*β) (j+1) Q V| ≤
      Real.exp (peaks (doubleIndex (scaleIndex n j)) β + peaks n β - (1-b) * β * L) := by
  intro W
  refine history_on_support hβ V j W J hJ ?_
  intro X hn
  have hw : 0 < W X :=
    mul_pos (coarseDensity_pos _ _ _ (wilsonDensity_pos _ β) X) (Real.exp_pos _)
  rw [abs_of_pos hw]
  exact generated_bound (n := scaleIndex n (j+1)) hb hb' hβ hz S box
    (fun i => u i X) R X (hu X) (localBound X) (cost X hn)

end HistoryChange



section Generated

variable {n : ℕ}

lemma coupled_pos (β : ℝ) (V : Field n) : 0 < coupledDensity n 4 β V :=
  coarseDensity_pos _ _ _ (wilsonDensity_pos n β) V

/-- Exact loss of the first generated density relative to the product
of reference peaks. The denominator of every individual kernel is kept. -/
def generatedCost (n : ℕ) (β : ℝ) : C(Field n, ℝ) where
  toFun V := peaks n β - Real.log (coupledDensity n 4 β V)
  continuous_toFun := continuous_const.sub ((coupledDensity n 4 β).continuous.log
    (fun V => (coupled_pos β V).ne'))

private theorem generatedCost_apply (n : ℕ) (β : ℝ) (V : Field n) :
    generatedCost n β V = peaks n β - Real.log (coupledDensity n 4 β V) := rfl

theorem generatedCost_gauge (β : ℝ) (g : StrongCouplingCrossing.Site 4 n → SU2)
    (V : Field n) : generatedCost n β (WilsonDyadicGeometry.gaugeAct g V) =
      generatedCost n β V := by
  have he := SU2WilsonAveragedGauge.coarseDensity_gauge n (4*β) (wilsonDensity n β)
    (SU2WilsonAssembly.ScaleTwo.fineDensity_gauge n β) g V
  simp only [generatedCost,ContinuousMap.coe_mk,coupledDensity,he]

/-- Every common lower bound on the action of lifts passes to the
cost of the generated density, with no error term. -/
theorem generatedCost_lower {β L : ℝ} (hβ : 0 ≤ β) (V : Field n)
    (hl : ∀ U, L ≤ β * classicalAction 4 V U) :
    L ≤ generatedCost n β V := by
  have ha : coupledDensity n 4 β V ≤ Real.exp (peaks n β - L) := by
    change (∫ U, wilsonDensity n β U * density n (4*β) (V,U)) ≤ _
    refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun U =>
      (mul_pos (wilsonDensity_pos n β U) (density_pos n (4*β) (V,U))).le)
      (integrable_const (Real.exp (peaks n β - L))) ?_).trans ?_
    case refine_2 => simp
    filter_upwards with U
    have hc := jointCost_ge_classicalAction hβ (by norm_num : (0:ℝ) ≤ 4) V U
    rw [jointCost_eq_log_density] at hc
    rw [← Real.log_le_log_iff (mul_pos (wilsonDensity_pos n β U)
      (density_pos n (4*β) (V,U))) (Real.exp_pos _), Real.log_exp]
    unfold peaks
    linarith only [hc,hl U]
  rw [← Real.log_le_log_iff (coupled_pos β V) (Real.exp_pos _),Real.log_exp] at ha
  change L ≤ peaks n β - Real.log (coupledDensity n 4 β V)
  linarith only [ha]


/-- Transfer a joint bound on the log tilt and the log absolute
insertion to the actual Haar density, before any subsequent kernels. -/
theorem generated_product {β b f g a L : ℝ} (hβ : 0 ≤ β) (hb : b ≤ 1) (X : Field n)
    (price : ∀ U, f+g ≤ b*β*classicalAction 4 X U)
    (ha : |a| ≤ Real.exp g) (cost : a ≠ 0 → ∀ U, L ≤ classicalAction 4 X U) :
    |coupledDensity n 4 β X * Real.exp f| * |a| ≤
      Real.exp (peaks n β - (1-b)*β*L) := by
  by_cases hn : a = 0
  · rw [hn,abs_zero,mul_zero]
    exact Real.exp_nonneg _
  have hc := generatedCost_lower (L:=f+g + (1-b)*β*L) hβ X
    (fun U => by
      linarith only [price U, mul_le_mul_of_nonneg_left (cost hn U)
        (mul_nonneg (sub_nonneg.mpr hb) hβ)])
  change _ ≤ peaks _ β - Real.log (coupledDensity _ 4 β X) at hc
  refine (mul_le_mul_of_nonneg_left ha (abs_nonneg _)).trans ?_
  rw [abs_of_pos (mul_pos (coupled_pos β X) (Real.exp_pos _)),
    ← Real.log_le_log_iff (mul_pos (mul_pos (coupled_pos β X) (Real.exp_pos _))
      (Real.exp_pos _)) (Real.exp_pos _),
    Real.log_mul (mul_pos (coupled_pos β X) (Real.exp_pos _)).ne' (Real.exp_pos _).ne',
    Real.log_mul (coupled_pos β X).ne' (Real.exp_pos _).ne',
    Real.log_exp,Real.log_exp,Real.log_exp]
  linarith only [hc]

theorem generatedCost_nonneg {β : ℝ} (hβ : 0 ≤ β) (V : Field n) :
    0 ≤ generatedCost n β V := by
  refine generatedCost_lower hβ V (fun U => mul_nonneg hβ ?_)
  rw [← sum_energy]
  exact sum_nonneg (fun i _ => energy_nonneg _ _ i)

/-- The maximal simultaneous change below a prescribed input that
preserves the given fraction of the generated log cost. -/
def maximalChange (b β : ℝ) (F : C(Field n,ℝ)) : C(Field n,ℝ) where
  toFun V := min (F V) (b * generatedCost n β V)
  continuous_toFun := F.continuous.min (continuous_const.mul (generatedCost n β).continuous)

theorem maximalChange_gauge (b β : ℝ) (F : C(Field n,ℝ))
    (g : StrongCouplingCrossing.Site 4 n → SU2) (V : Field n)
    (h : F (WilsonDyadicGeometry.gaugeAct g V) = F V) :
    maximalChange b β F (WilsonDyadicGeometry.gaugeAct g V) = maximalChange b β F V := by
  simp only [maximalChange,ContinuousMap.coe_mk,h,generatedCost_gauge]

theorem maximalChange_iff (b β : ℝ) (F : C(Field n,ℝ)) (V : Field n) (x : ℝ) :
    x ≤ maximalChange b β F V ↔ x ≤ F V ∧
      coupledDensity n 4 β V * Real.exp x ≤
        Real.exp (peaks n β - (1-b) * generatedCost n β V) := by
  rw [← Real.log_le_log_iff (mul_pos (coupled_pos β V) (Real.exp_pos _))
    (Real.exp_pos _),Real.log_mul (coupled_pos β V).ne' (Real.exp_pos _).ne',
    Real.log_exp,Real.log_exp]
  simp only [maximalChange,ContinuousMap.coe_mk,le_min_iff]
  apply and_congr_right
  intro _
  rw [generatedCost_apply]
  constructor <;> intro hx <;> linarith

theorem maximalChange_bound {b β z L : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) (hβ : 0 ≤ β)
    (hz : z ∈ Set.Icc (0:ℝ) 1) (F : C(Field n,ℝ)) (V : Field n)
    (hL : ∀ U, L ≤ classicalAction 4 V U) :
    coupledDensity n 4 β V * Real.exp (z * maximalChange b β F V) ≤
      Real.exp (peaks n β - (1-b)*β*L) := by
  have hn := mul_nonneg hb (generatedCost_nonneg hβ V)
  have he : z * maximalChange b β F V ≤ b * generatedCost n β V :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hz.1).trans
      (mul_le_of_le_one_left hn hz.2)
  have hh := generatedCost_lower hβ V (fun U => mul_le_mul_of_nonneg_left (hL U) hβ)
  rw [← Real.log_le_log_iff (mul_pos (coupled_pos β V) (Real.exp_pos _))
    (Real.exp_pos _),Real.log_mul (coupled_pos β V).ne' (Real.exp_pos _).ne',
    Real.log_exp,Real.log_exp]
  have hw := mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hb')
  rw [generatedCost_apply] at hw he
  linarith only [hw,he]


/-- The selected perturbation before any retention. -/
def fullChange (β : ℝ) (S : Finset (Plaquette 4 n)) (R : Plaquette 4 n → C(ℝ,ℝ)) :
    C(Field n,ℝ) where
  toFun V := ∑ p ∈ S, R p (β * plaquetteAction p V)
  continuous_toFun := by fun_prop

theorem fullChange_gauge (β : ℝ) (S : Finset (Plaquette 4 n))
    (R : Plaquette 4 n → C(ℝ,ℝ)) (g : StrongCouplingCrossing.Site 4 n → SU2)
    (V : Field n) : fullChange β S R (WilsonDyadicGeometry.gaugeAct g V) =
      fullChange β S R V := by
  simp only [fullChange,ContinuousMap.coe_mk,SU2WilsonAssembly.ScaleTwo.plaquetteAction_gauge]

/-- At fixed middle field, the exact cost can only reduce the retention
required by the finite-range allocation. -/
theorem change_le_maximal {b β : ℝ} (hb : 0 < b) (hβ : 0 ≤ β)
    (S : Finset (Plaquette 4 n)) (box : Plaquette 4 n → Finset (Item n))
    (u : Plaquette 4 n → ℝ) (R : Plaquette 4 n → C(ℝ,ℝ))
    (V : Field n) (hu : ∀ i ∈ S, 0 ≤ u i)
    (localBound : ∀ U, ∀ i ∈ S, R i (β * plaquetteAction i V) ≤
      u i * (β * ∑ q ∈ box i, energy V U q)) :
    change b β S box u R V ≤ maximalChange b β (fullChange β S R) V := by
  change _ ≤ min (fullChange β S R V) (b * generatedCost n β V)
  apply le_min
  · exact sum_le_sum fun p _ => sub_nonneg.mp
      (retained_nonneg b S box u (fun i => R i (β * plaquetteAction i V)) hb p)
  rw [← div_le_iff₀' hb]
  apply generatedCost_lower hβ
  intro U
  have ha := allocation_bound b S box u (fun i => R i (β * plaquetteAction i V))
    hb hu (fun q => β * energy V U q) (fun q => mul_nonneg hβ (energy_nonneg _ _ q))
    (by simpa only [← mul_sum] using localBound U)
    (show (1:ℝ) ∈ Set.Icc (0:ℝ) 1 from ⟨zero_le_one,le_rfl⟩)
  rw [one_mul,← mul_sum,sum_energy] at ha
  exact (div_le_iff₀' hb).mpr ha

theorem maximal_exact {b β : ℝ} (hb : 0 < b) (hβ : 0 ≤ β)
    (S : Finset (Plaquette 4 n)) (box : Plaquette 4 n → Finset (Item n))
    (u : Plaquette 4 n → ℝ) (R : Plaquette 4 n → C(ℝ,ℝ))
    (V : Field n) (hu : ∀ i ∈ S, 0 ≤ u i)
    (localBound : ∀ U, ∀ i ∈ S, R i (β * plaquetteAction i V) ≤
      u i * (β * ∑ q ∈ box i, energy V U q)) (hs : ∀ q, load S box u q ≤ b) :
    maximalChange b β (fullChange β S R) V = fullChange β S R V := by
  refine le_antisymm (min_le_left _ _) (le_trans ?_
    (change_le_maximal hb hβ S box u R V hu localBound))
  exact sum_le_sum fun p _ => (unchanged b S box u
    (fun i => R i (β * plaquetteAction i V)) hb p (fun q _ => hs q)).ge

/-- Tilt of the actual first density. The original interaction can
contain all the selected plaquettes jointly. -/
def maximalDensity (b β z : ℝ) (F : C(Field n,ℝ)) : C(Field n,ℝ) :=
  coupledDensity n 4 β *
    ⟨fun X => Real.exp (z * maximalChange b β F X),by fun_prop⟩

theorem maximal_history {β b z L : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) (hβ : 0 ≤ β)
    (hz : z ∈ Set.Icc (0:ℝ) 1) (V : Field n) (j : ℕ)
    (F J : C(Field (doubleIndex (scaleIndex n j)),ℝ)) (hJ : ∀ X, |J X| ≤ 1)
    (cost : ∀ X, J X ≠ 0 → ∀ U, L ≤ classicalAction 4 X U) :
    let W := maximalDensity b β z F
    let Q := W * (1-J)
    |SU2WilsonAveragedChain.density n (4*β) (j+1) W V -
     SU2WilsonAveragedChain.density n (4*β) (j+1) Q V| ≤
      Real.exp (peaks (doubleIndex (scaleIndex n j)) β + peaks n β - (1-b) * β * L) := by
  intro W
  refine history_on_support hβ V j W J hJ ?_
  intro X hn
  have hw : 0 < W X := mul_pos (coupled_pos β X) (Real.exp_pos _)
  rw [abs_of_pos hw]
  exact maximalChange_bound hb hb' hβ hz F X (cost X hn)

end Generated



section Restoration

variable {n : ℕ}

/-- Part of the prescribed change kept in the action by the
pointwise density reserve. -/
def retainedChange (b β : ℝ) (F : C(Field n,ℝ)) : C(Field n,ℝ) :=
  F - maximalChange b β F

theorem retainedChange_eq (b β : ℝ) (F : C(Field n,ℝ)) (V : Field n) :
    retainedChange b β F V = max (F V - b * generatedCost n β V) 0 := by
  change F V - min (F V) (b * generatedCost n β V) = _
  rcases le_total (F V) (b * generatedCost n β V) with h | h
  · rw [min_eq_left h,max_eq_right (sub_nonpos.mpr h),sub_self]
  rw [min_eq_right h,max_eq_left (sub_nonneg.mpr h)]

/-- At positive restoration the last cost K enters the reserve additively.
H and K include their common factor β. The error e compares the selected
change F with a classical upper bound Y. -/
theorem restored_bound {b β t z H K Y e ε : ℝ}
    (hb : b ∈ Set.Icc (0:ℝ) 1) (hβ : 0 ≤ β) (ht : 0 ≤ t)
    (hz : z ∈ Set.Icc (0:ℝ) 1) (F : C(Field n,ℝ)) (V : Field n)
    (hl : ∀ U, H ≤ β * classicalAction 4 V U)
    (hf : F V ≤ Y+e) (he : 0 ≤ e)
    (cap : t * max (Y-b*H) 0 ≤ (1-ε)*((1-b)*H+K)) :
    maximalDensity b β z F V * Real.exp (t * retainedChange b β F V - K) ≤
      Real.exp (peaks n β - ε*((1-b)*H+K) + t*e) := by
  have hh := generatedCost_lower hβ V hl
  have hu : retainedChange b β F V ≤ max (Y-b*H) 0 + e := by
    rw [retainedChange_eq]
    exact max_le
      (by linarith only [hf,mul_le_mul_of_nonneg_left hh hb.1,le_max_left (Y-b*H) 0])
      (add_nonneg (le_max_right _ _) he)
  have hc : z*maximalChange b β F V ≤ b*generatedCost n β V :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hz.1).trans
      (mul_le_of_le_one_left (mul_nonneg hb.1 (generatedCost_nonneg hβ V)) hz.2)
  change coupledDensity n 4 β V * Real.exp (z * maximalChange b β F V) * _ ≤ _
  rw [← Real.log_le_log_iff (mul_pos (mul_pos (coupled_pos β V)
    (Real.exp_pos _)) (Real.exp_pos _)) (Real.exp_pos _),
    Real.log_mul (mul_pos (coupled_pos β V) (Real.exp_pos _)).ne' (Real.exp_pos _).ne',
    Real.log_mul (coupled_pos β V).ne' (Real.exp_pos _).ne',
    Real.log_exp,Real.log_exp,Real.log_exp]
  have h₀ : generatedCost n β V = peaks n β - Real.log (coupledDensity n 4 β V) := rfl
  linarith only [hc,h₀, mul_le_mul_of_nonneg_left hu ht,cap,
    mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hb.2)]

/-- Reverse estimate from a trial. H is now an upper bound on the
generated cost, as obtained by integration on a neighborhood of a lift.
The full retained interaction is restored at t = 1. -/
theorem restored_trial {b β t H K Y : ℝ} (hb : b ∈ Set.Icc (0:ℝ) 1)
    (ht : 0 ≤ t) (F : C(Field n,ℝ)) (V : Field n)
    (hh : generatedCost n β V ≤ H) (hy : Y ≤ F V) (hp : b*H < Y) :
    Real.exp (peaks n β - (1-b)*H-K + t*(Y-b*H)) ≤
      maximalDensity b β 1 F V * Real.exp (t * retainedChange b β F V - K) := by
  have he : b*generatedCost n β V ≤ F V :=
    (mul_le_mul_of_nonneg_left hh hb.1).trans (hp.le.trans hy)
  have hd : maximalChange b β F V = b*generatedCost n β V := min_eq_right he
  change _ ≤ coupledDensity n 4 β V * Real.exp (1 * maximalChange b β F V) * _
  rw [← Real.log_le_log_iff (Real.exp_pos _) (mul_pos (mul_pos (coupled_pos β V)
    (Real.exp_pos _)) (Real.exp_pos _)),
    Real.log_mul (mul_pos (coupled_pos β V) (Real.exp_pos _)).ne' (Real.exp_pos _).ne',
    Real.log_mul (coupled_pos β V).ne' (Real.exp_pos _).ne',
    Real.log_exp,Real.log_exp,Real.log_exp,retainedChange_eq,hd,
    max_eq_left (sub_nonneg.mpr he)]
  have h₀ : generatedCost n β V = peaks n β - Real.log (coupledDensity n 4 β V) := rfl
  linarith only [h₀,mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hb.2),
    mul_le_mul_of_nonneg_left (sub_le_sub hy (mul_le_mul_of_nonneg_left hh hb.1)) ht]

/-- Universal lower endpoint for the history test. -/
theorem threshold_lower {H K Y : ℝ} (hk : 0 ≤ K) (hy : Y ≤ 127/10*H)
    (ht : 99999/100000*H < Y) :
    1/1170001 ≤ (H/100000+K)/(Y-99999/100000*H) := by
  rw [le_div_iff₀ (sub_pos.mpr ht)]
  linarith

/-- A period with zero later penalties beats any restoration at .000098. -/
theorem threshold_upper {H Y : ℝ} (hh : H ≤ 10681/10000) (hy : 117719/100000 ≤ Y) :
    (H/100000)/(Y-99999/100000*H) < 98/1000000 := by
  rw [div_lt_iff₀ (by linarith : 0 < Y-99999/100000*H)]
  linarith

end Restoration


namespace ScoreProfile

/-! A change is a function of the vector of inserted one-face scores.
Its positive variation in any one coordinate is limited to the increment
of that coordinate. The budget can depend on an entire field history. -/

variable {ι Ω : Type*} [Fintype ι]

/-- Sum of the positive coordinate increments. -/
def rise (x y : ι → ℝ) : ℝ := ∑ i, max (x i - y i) 0

theorem rise_nonneg (x y : ι → ℝ) : 0 ≤ rise x y :=
  sum_nonneg fun _ _ => le_max_right _ _

@[simp] theorem rise_self (x : ι → ℝ) : rise x x = 0 := by simp [rise]

theorem rise_triangle (x y z : ι → ℝ) : rise x z ≤ rise x y + rise y z := by
  unfold rise
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => max_le ?_ (add_nonneg (le_max_right _ _) (le_max_right _ _))
  exact le_trans (le_of_eq (by ring : x i-z i = (x i-y i)+(y i-z i)))
    (add_le_add (le_max_left _ _) (le_max_left _ _))

/-- The directed bound expresses both monotonicity and the slope limit. -/
def Controlled (f : (ι → ℝ) → ℝ) : Prop :=
  ∀ x y, f x ≤ f y + rise x y

theorem Controlled.monotone {f : (ι → ℝ) → ℝ} (hf : Controlled f) :
    Monotone f := by
  intro x y h
  have he : rise x y = 0 := sum_eq_zero fun i _ => max_eq_right (sub_nonpos.mpr (h i))
  exact (hf x y).trans_eq (by rw [he,add_zero])

theorem sum_controlled : Controlled (fun x : ι → ℝ => ∑ i, x i) := by
  intro x y
  rw [add_comm, ← sub_le_iff_le_add, ← sum_sub_distrib]
  exact sum_le_sum fun _ _ => le_max_left _ _

/-- Writing the charge as an infimum retains all tests, even when
no maximizing infinite-volume configuration is known to exist. -/
def envelope (E : Ω → ℝ) (Y : Ω → ι → ℝ) (b : ℝ) (x : ι → ℝ) :=
  min (∑ i, x i) (⨅ ω, b * E ω + rise x (Y ω))

variable [Nonempty Ω] (E : Ω → ℝ) (Y : Ω → ι → ℝ)

omit [Nonempty Ω] in
theorem envelope_le {b : ℝ} (hb : 0 ≤ b) (he : ∀ ω, 0 ≤ E ω)
    (x : ι → ℝ) (ω : Ω) : envelope E Y b x ≤ b * E ω + rise x (Y ω) := by
  have hd : BddBelow (Set.range fun v => b * E v + rise x (Y v)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨v,rfl⟩
    exact add_nonneg (mul_nonneg hb (he v)) (rise_nonneg _ _)
  exact (min_le_right _ _).trans (ciInf_le hd ω)

theorem le_envelope {b : ℝ} {a : ℝ} {x : ι → ℝ}
    (h : a ≤ ∑ i, x i) (test : ∀ ω, a ≤ b * E ω + rise x (Y ω)) :
    a ≤ envelope E Y b x := le_min h (le_ciInf test)

theorem envelope_controlled {b : ℝ} (hb : 0 ≤ b) (he : ∀ ω, 0 ≤ E ω) :
    Controlled (envelope E Y b) := by
  intro x y
  rw [← sub_le_iff_le_add]
  apply le_envelope
  · rw [sub_le_iff_le_add]
    exact (min_le_left _ _).trans (sum_controlled x y)
  intro ω
  rw [sub_le_iff_le_add]
  linarith only [envelope_le E Y hb he x ω,rise_triangle x y (Y ω)]

omit [Nonempty Ω] in
theorem envelope_budget {b : ℝ} (hb : 0 ≤ b) (he : ∀ ω, 0 ≤ E ω) (ω : Ω) :
    envelope E Y b (Y ω) ≤ b * E ω := by
  simpa only [rise_self,add_zero] using envelope_le E Y hb he (Y ω) ω

/-- The largest change in the prescribed class. A strict excess at
even one argument forces a strict excess on a tested field. -/
theorem envelope_iff {b : ℝ} (hb : 0 ≤ b) (he : ∀ ω, 0 ≤ E ω)
    (f : (ι → ℝ) → ℝ) (hf : Controlled f) (hs : ∀ x, f x ≤ ∑ i, x i) :
    (∀ x, f x ≤ envelope E Y b x) ↔ ∀ ω, f (Y ω) ≤ b * E ω := by
  constructor
  · intro h ω
    exact (h _).trans (envelope_budget E Y hb he ω)
  · intro h x
    exact le_envelope E Y (hs x) fun ω =>
      (hf x (Y ω)).trans (add_le_add_left (h ω) _)

theorem strict_trial {b : ℝ} (hb : 0 ≤ b) (he : ∀ ω, 0 ≤ E ω)
    (f : (ι → ℝ) → ℝ) (hf : Controlled f) (hs : ∀ x, f x ≤ ∑ i, x i)
    {x : ι → ℝ} (hx : envelope E Y b x < f x) :
    ∃ ω, b * E ω < f (Y ω) := by
  by_contra! h
  exact hx.not_ge ((envelope_iff E Y hb he f hf hs).mpr h x)


theorem rise_norm (x y : ι → ℝ) :
    rise x y ≤ Fintype.card ι * ‖x - y‖ := by
  have hh (i : ι) : max (x i - y i) 0 ≤ ‖x-y‖ :=
    max_le ((le_abs_self _).trans (norm_le_pi_norm (x-y) i)) (norm_nonneg _)
  simpa only [rise,sum_const,card_univ,nsmul_eq_mul] using
    sum_le_sum (s := univ) (fun i _ => hh i)

theorem Controlled.continuous {f : (ι → ℝ) → ℝ} (hf : Controlled f) :
    Continuous f := by
  suffices LipschitzWith (Fintype.card ι) f from this.continuous
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [dist_eq_norm,dist_eq_norm,Real.norm_eq_abs]
  push_cast
  have h := rise_norm y x
  rw [norm_sub_rev] at h
  exact abs_sub_le_iff.mpr ⟨by linarith only [hf x y,rise_norm x y],
    by linarith only [hf y x,h]⟩

/-- All six scores in the small-field region pass through exactly.
Either a positive change above the threshold costs at least one, or
the sum of changes is paid by the small-field charge. -/
theorem envelope_germ (hc : Fintype.card ι ≤ 6) {b : ℝ} (hb : 9/10 ≤ b)
    (he : ∀ ω, 0 ≤ E ω)
    (h : ∀ ω, 1 ≤ E ω ∨ (∑ i, Y ω i) ≤ 143/160 * E ω)
    {x : ι → ℝ} (hx : ∀ i, x i ≤ 1/25) :
    envelope E Y b x = ∑ i, x i := by
  refine le_antisymm (min_le_left _ _) (le_envelope E Y le_rfl ?_)
  intro ω
  rcases h ω with hl|hs
  · have hc' : (Fintype.card ι : ℝ) ≤ 6 := by exact_mod_cast hc
    have hu := sum_le_sum (s:=univ) (fun i _ => hx i)
    rw [sum_const,card_univ,nsmul_eq_mul] at hu
    linarith only [hc',hu,hl,mul_le_mul_of_nonneg_right hb (he ω),rise_nonneg x (Y ω)]
  · have hw : (∑ i, Y ω i) ≤ b * E ω :=
      hs.trans (mul_le_mul_of_nonneg_right (by linarith only [hb]) (he ω))
    exact (sum_controlled x (Y ω)).trans (add_le_add_left hw _)

/-- The extra retention for an energy reserve `1-b` tends uniformly
to zero on sets with bounded positive score. -/
theorem reserve_error {b : ℝ} (hb : b ∈ Set.Icc (0:ℝ) 1) (he : ∀ ω, 0 ≤ E ω)
    (x : ι → ℝ) :
    envelope E Y 1 x - envelope E Y b x ∈
      Set.Icc (0:ℝ) ((1-b) * ∑ i, max (x i) 0) := by
  constructor
  · refine sub_nonneg.mpr (le_envelope E Y (min_le_left _ _) ?_)
    intro ω
    exact (envelope_le E Y hb.1 he x ω).trans
      (add_le_add_left (mul_le_mul_of_nonneg_right hb.2 (he ω)) _)
  rw [sub_le_comm]
  have hp : (∑ i, x i) ≤ ∑ i, max (x i) 0 := sum_le_sum fun _ _ => le_max_left _ _
  have hn : 0 ≤ 1-b := sub_nonneg.mpr hb.2
  have hm : envelope E Y 1 x ≤ ∑ i, x i := min_le_left _ _
  refine le_envelope E Y ((sub_le_self _
    (mul_nonneg hn (sum_nonneg fun _ _ => le_max_right _ _))).trans hm) ?_
  intro ω
  have hu := mul_le_mul_of_nonneg_right hn (rise_nonneg x (Y ω))
  linarith only [mul_le_mul_of_nonneg_left (hm.trans hp) hn,
    mul_le_mul_of_nonneg_left (envelope_le E Y zero_le_one he x ω) hb.1,hu]

omit [Nonempty Ω] in
/-- Passing to a nearby score vector only spends the sum of its
positive coordinate errors. -/
theorem perturbation_bound {b : ℝ} (hb : 0 ≤ b) (he : ∀ ω, 0 ≤ E ω)
    (f : (ι → ℝ) → ℝ) (hf : Controlled f)
    (h : ∀ x, f x ≤ envelope E Y b x) (x : ι → ℝ) (ω : Ω) :
    f x ≤ b * E ω + rise x (Y ω) := by
  exact (hf x (Y ω)).trans (add_le_add_left
    ((h _).trans (envelope_budget E Y hb he ω)) _)

section RestorationProfile

/-- Coordinatewise clipping is the smallest monotone profile agreeing
with the sum on the entire lower orthant. -/
def floorSum (u : ℝ) (x : ι → ℝ) := ∑ i, min (x i) u

theorem floorSum_le (u : ℝ) (x : ι → ℝ) : floorSum u x ≤ ∑ i, x i :=
  sum_le_sum fun _ _ => min_le_left _ _

theorem floorSum_eq {u : ℝ} {x : ι → ℝ} (h : ∀ i, x i ≤ u) :
    floorSum u x = ∑ i, x i := sum_congr rfl fun i _ => min_eq_left (h i)

theorem floorSum_controlled (u : ℝ) : Controlled (floorSum (ι := ι) u) := by
  intro x y
  unfold floorSum rise
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rcases le_total (y i) u with h|h
  · rw [min_eq_left h]
    linarith only [min_le_left (x i) u, le_max_left (x i-y i) 0]
  · rw [min_eq_right h]
    exact (min_le_right _ _).trans (le_add_of_nonneg_right (le_max_right _ _))

theorem floorSum_minimal {u : ℝ} (f : (ι → ℝ) → ℝ) (hf : Controlled f)
    (hg : ∀ x : ι → ℝ, (∀ i, x i ≤ u) → f x = ∑ i, x i) (x : ι → ℝ) :
    floorSum u x ≤ f x := by
  have hh := hf.monotone (show (fun i => min (x i) u) ≤ x from fun i => min_le_left _ _)
  rw [hg _ (fun _ => min_le_right _ _)] at hh
  exact hh

omit [Nonempty Ω] in
/-- A prescribed positive restoration is feasible with a stationary
reserve exactly when the clipped sum itself passes every lift test. -/
theorem restoration_iff (b u : ℝ) {t : ℝ} (ht : t ≤ 1) :
    (∃ f : (ι → ℝ) → ℝ, Controlled f ∧ (∀ x, f x ≤ ∑ i, x i) ∧
      (∀ x : ι → ℝ, (∀ i, x i ≤ u) → f x = ∑ i, x i) ∧
      ∀ ω, f (Y ω) + t * ((∑ i, Y ω i) - f (Y ω)) ≤ b * E ω) ↔
      ∀ ω, floorSum u (Y ω) + t * ((∑ i, Y ω i) - floorSum u (Y ω)) ≤ b * E ω := by
  constructor
  · rintro ⟨f,hf,_,hg,he⟩ ω
    linarith only [he ω, mul_le_mul_of_nonneg_left (floorSum_minimal f hf hg (Y ω))
      (sub_nonneg.mpr ht)]
  · exact fun h => ⟨floorSum u, floorSum_controlled _,floorSum_le _,fun _ => floorSum_eq,h⟩

/-- Budget left at a lift for the removed part after pricing restoration
of a fraction t of the retained part. -/
def allowance (b t : ℝ) (ω : Ω) := (b * E ω - t * ∑ i, Y ω i) / (1-t)

omit [Nonempty Ω] in
theorem le_allowance {b t a : ℝ} (ht : t < 1) (ω : Ω) :
    a ≤ allowance E Y b t ω ↔ a + t * ((∑ i, Y ω i) - a) ≤ b * E ω := by
  rw [allowance, le_div_iff₀ (sub_pos.mpr ht)]
  constructor <;> intro ha <;> linarith

/-- Largest profile for simultaneous extraction and fractional
restoration in a prescribed collection of histories. -/
def restorable (b t : ℝ) := envelope (allowance E Y b t) Y 1

theorem restorable_iff {b t : ℝ} (ht : t < 1) (ha : ∀ ω, 0 ≤ allowance E Y b t ω)
    (f : (ι → ℝ) → ℝ) (hf : Controlled f) (hs : ∀ x, f x ≤ ∑ i, x i) :
    (∀ x, f x ≤ restorable E Y b t x) ↔
      ∀ ω, f (Y ω) + t * ((∑ i, Y ω i) - f (Y ω)) ≤ b * E ω := by
  unfold restorable
  rw [envelope_iff _ _ zero_le_one ha f hf hs]
  simp only [one_mul, le_allowance E Y ht]

/-- The affordable positive restoration is uniform in the number of
marks and in the length of the tested chains. All costs are in units
of the original coupling. -/
theorem restorable_bound (he : ∀ ω, 0 ≤ E ω)
    (hf : ∀ ω, floorSum (1/25) (Y ω) +
      1/21*((∑ i, Y ω i) - floorSum (1/25) (Y ω)) ≤ 224/225 * E ω)
    (hp : ∀ ω, (∑ i, max (Y ω i) 0) ≤ 127/10 * E ω) :
    let f := restorable E Y (99999/100000) (1/21)
    Controlled f ∧ (∀ x, floorSum (1/25) x ≤ f x ∧ f x ≤ ∑ i, x i) ∧
    ∀ ω, ∀ z ∈ Set.Icc (0:ℝ) 1,
      z * f (Y ω) + 1/21 * ((∑ i, Y ω i) - f (Y ω)) ≤ 99999/100000 * E ω := by
  have ht := (by norm_num : (1:ℝ)/21 < 1)
  have hc (ω : Ω) : (∑ i, Y ω i) ≤ 127/10 * E ω :=
    (sum_le_sum (s:=univ) (fun i _ => le_max_left (Y ω i) 0)).trans (hp ω)
  have ha (ω : Ω) : 0 ≤ allowance E Y (99999/100000) (1/21) ω := by
    rw [le_allowance _ _ ht,sub_zero,zero_add]
    linarith only [hc ω, he ω]
  let f := restorable E Y (99999/100000) (1/21)
  have low (x : ι → ℝ) : floorSum (1/25) x ≤ f x := by
    exact (restorable_iff E Y ht ha _ (floorSum_controlled _) (floorSum_le _)).mpr
      (fun ω => by linarith only [hf ω, he ω]) x
  have high (x : ι → ℝ) : f x ≤ ∑ i, x i := min_le_left _ _
  have h : Controlled f := envelope_controlled _ _ zero_le_one ha
  refine ⟨h,fun x => ⟨low x,high x⟩,?_⟩
  intro ω z hz
  rcases le_total 0 (f (Y ω)) with hn|hn
  · have H := (restorable_iff E Y ht ha f h high).mp (fun _ => le_rfl) ω
    exact le_trans (add_le_add_left (mul_le_of_le_one_left hn hz.2) _) H
  · have hd : (∑ i, Y ω i) - f (Y ω) ≤ ∑ i, max (Y ω i) 0 := by
      refine le_trans (sub_le_sub_left (low _) _) ?_
      unfold floorSum
      rw [← sum_sub_distrib]
      refine sum_le_sum fun i _ => ?_
      rcases le_total (Y ω i) (1/25) with hm|hm
      · rw [min_eq_left hm,sub_self]
        exact le_max_right _ _
      · rw [min_eq_right hm]
        exact (sub_le_self _ (by norm_num : (0:ℝ) ≤ 1/25)).trans (le_max_left _ _)
    change z * f (Y ω) + 1/21 * ((∑ i, Y ω i) - f (Y ω)) ≤ _
    linarith only [hd,hp ω,he ω,mul_nonpos_of_nonneg_of_nonpos hz.1 hn]

/-- If the budget uses the full stationary cost, the largest retained
score equals the largest excess of the raw sum over that cost. This
direction gives the upper bound even away from the test set. -/
theorem retention_cap {M : ℝ} (hm : 0 ≤ M)
    (bound : ∀ ω, (∑ i, Y ω i) - E ω ≤ M) (x : ι → ℝ) :
    (∑ i, x i) - envelope E Y 1 x ≤ M := by
  rw [sub_le_comm]
  refine le_envelope _ _ (sub_le_self _ hm) ?_
  intro ω
  linarith only [bound ω,sum_controlled x (Y ω)]

/-- Near any witness attaining the largest raw excess, a positive
fraction of the retained interaction recovers the corresponding
exponential rate. The estimate does not require attainment. -/
theorem restoration_rate {t M e : ℝ} (ht : 0 ≤ t) (hm : 0 ≤ M)
    (he : ∀ ω, 0 ≤ E ω) (bound : ∀ ω, (∑ i, Y ω i) - E ω ≤ M)
    (ω : Ω) (trial : M - e ≤ (∑ i, Y ω i) - E ω) :
    let f := envelope E Y 1 (Y ω)
    let g := (∑ i, Y ω i) - f
    M - e ≤ g ∧ f + t * g - E ω ∈ Set.Icc (t * M - (1+t)*e) (t * M) := by
  have hh := envelope_budget E Y zero_le_one he ω
  have hc := retention_cap E Y hm bound (Y ω)
  rw [one_mul] at hh
  intro f g
  have lo : M - e ≤ g := trial.trans (sub_le_sub_left hh _)
  have hi : g ≤ M := hc
  have hs : f + g = ∑ i, Y ω i := add_sub_cancel _ _
  have hf : f ≤ E ω := hh
  exact ⟨lo, by linarith only [hs,hi,trial,mul_le_mul_of_nonneg_left lo ht],
    by linarith only [hf,mul_le_mul_of_nonneg_left hi ht]⟩


/-- The extra fraction must be included before testing a local cap.
This formula is pointwise sharp for the prescribed cap, including at a
negative raw sum. -/
theorem least_retained {F H t G : ℝ} (ht : t < 1) :
    max (F-H) 0 / (1-t) ≤ G ↔ 0 ≤ G ∧ F-G+t*G ≤ H := by
  rw [div_le_iff₀ (sub_pos.mpr ht),max_le_iff]
  constructor
  · rintro ⟨hl,hu⟩
    exact ⟨nonneg_of_mul_nonneg_left hu (sub_pos.mpr ht),by linarith⟩
  · rintro ⟨hn,hc⟩
    exact ⟨by linarith,mul_nonneg hn (sub_nonneg.mpr ht.le)⟩

/-- Proportional division of this correction among the positive excesses
over the floor requires at most the available sum of those excesses. -/
theorem shared_retention {F C H t : ℝ} (ht : t < 1)
    (hc : C ≤ F) (hp : C+t*(F-C) ≤ H) :
    max (F-H) 0 / (1-t) ≤ F-C := by
  rw [least_retained ht]
  exact ⟨sub_nonneg.mpr hc, by linarith⟩

/-- Reserving 1/21 of the retained interaction increases a cap-based
correction by exactly five percent. -/
theorem correction_factor (F H : ℝ) :
    max (F-H) 0 / (1-(1:ℝ)/21) = 21/20 * max (F-H) 0 := by ring

end RestorationProfile

section TwoSteps
variable {n : ℕ}

/-- A fine lift and its middle field. The terminal field is fixed
to the identity for the stationary two-step test. -/
abbrev History (n : ℕ) := Field (doubleIndex (doubleIndex n)) × Field (doubleIndex n)

def twoCost (n : ℕ) (ω : History n) :=
  classicalAction 4 ω.2 ω.1 + 4 * softPenalty (n := n) 1 ω.2

theorem twoCost_nonneg (n : ℕ) (ω : History n) : 0 ≤ twoCost n ω := by
  unfold twoCost
  rw [← sum_energy]
  exact add_nonneg (sum_nonneg fun _ _ => energy_nonneg _ _ _)
    (mul_nonneg (by norm_num) (softPenalty_nonneg _ _))

/-- The measured face coordinates are divided by the original coupling. -/
def scores (β : ℝ) (p : ι → Plaquette 4 n) (R : ι → C(ℝ,ℝ)) (V : Field n) : ι → ℝ :=
  fun i => R i (β * plaquetteAction (p i) V) / β

/-- Apply the finite-volume envelope using the cost of the same two
averaged steps and the same face changes that enter the density. -/
def twoChange (n : ℕ) (b β : ℝ) (p : ι → Plaquette 4 (doubleIndex n))
    (R : ι → C(ℝ,ℝ)) (V : Field (doubleIndex n)) :=
  β * envelope (twoCost n) (fun ω => scores β p R ω.2) b (scores β p R V)

theorem twoChange_continuous {b : ℝ} (hb : 0 ≤ b) (β : ℝ)
    (p : ι → Plaquette 4 (doubleIndex n)) (R : ι → C(ℝ,ℝ)) :
    Continuous (twoChange n b β p R) := by
  have hc : Continuous (scores β p R) := by unfold scores; fun_prop
  exact continuous_const.mul
    ((envelope_controlled (twoCost n) _ hb (twoCost_nonneg n)).continuous.comp hc)

theorem twoChange_gauge (b β : ℝ) (p : ι → Plaquette 4 (doubleIndex n))
    (R : ι → C(ℝ,ℝ)) (g : StrongCouplingCrossing.Site 4 (doubleIndex n) → SU2)
    (V : Field (doubleIndex n)) :
    twoChange n b β p R (WilsonDyadicGeometry.gaugeAct g V) = twoChange n b β p R V := by
  have h : scores β p R (WilsonDyadicGeometry.gaugeAct g V) = scores β p R V := by
    funext i
    simp only [scores,SU2WilsonAssembly.ScaleTwo.plaquetteAction_gauge]
  rw [twoChange,twoChange,h]

/-- Pointwise reserve in the actual normalized two-step law. No
lower bound on a path mean is required. The charge is valid for
every family of continuous single-plaquette responses. -/
theorem twoChange_log_bound {b β z : ℝ} (hb : 0 ≤ b) (hβ : 0 ≤ β)
    (hz : z ∈ Set.Icc (0:ℝ) 1)
    (p : ι → Plaquette 4 (doubleIndex n)) (R : ι → C(ℝ,ℝ)) (ω : History n) :
    Real.log (wilsonDensity (doubleIndex n) β ω.1 *
        density (doubleIndex n) (4*β) (ω.2,ω.1) *
        density n (4*β) (1,ω.2)) + z * twoChange n b β p R ω.2 ≤
      peaks (doubleIndex n) β + peaks n β - (1-b) * β * twoCost n ω := by
  have hm := envelope_budget (twoCost n) (fun s => scores β p R s.2)
    hb (twoCost_nonneg n) ω
  have hc : z * twoChange n b β p R ω.2 ≤ β * (b * twoCost n ω) :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm hβ) hz.1).trans
      (mul_le_of_le_one_left (mul_nonneg hβ (mul_nonneg hb (twoCost_nonneg n ω))) hz.2)
  have he := jointCost_ge_classicalAction hβ (by norm_num : (0:ℝ) ≤ 4) ω.2 ω.1
  rw [jointCost_eq_log_density] at he
  have hl := sum_le_sum (fun j (_ : j ∈ (univ : Finset (Link 4 n))) =>
    relativeKernelCost_ge (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hβ)
      (norm_mean_le ω.2 j) ((1 : Field n) j))
  rw [← mul_sum, sum_relativeKernelCost_eq_log_density] at hl
  rw [Real.log_mul (mul_pos (wilsonDensity_pos _ _ _) (density_pos _ _ _)).ne'
    (density_pos _ _ _).ne']
  unfold twoCost peaks softPenalty at *
  linarith only [hc,he,hl]

end TwoSteps

section FirstStep

variable {n : ℕ}

/-- Only the first cost is used, allowing arbitrary future fields. -/
def firstCost (n : ℕ) (ω : Field (doubleIndex n) × Field n) := classicalAction 4 ω.2 ω.1

theorem firstCost_nonneg (n : ℕ) (ω : Field (doubleIndex n) × Field n) : 0 ≤ firstCost n ω := by
  rw [firstCost, ← sum_energy]
  exact sum_nonneg (fun i _ => energy_nonneg _ _ i)

/-- The change is continuous under the score bounds. It uses no
information about where the history will be read out. -/
def firstProfile (β : ℝ) (p : ι → Plaquette 4 n) (R : ι → C(ℝ,ℝ)) :=
  restorable (firstCost n) (fun ω => scores β p R ω.2) (99999/100000) (1/21)

theorem firstProfile_gauge (β : ℝ) (p : ι → Plaquette 4 n) (R : ι → C(ℝ,ℝ))
    (g : StrongCouplingCrossing.Site 4 n → SU2) (V : Field n) :
    firstProfile β p R (scores β p R (WilsonDyadicGeometry.gaugeAct g V)) =
      firstProfile β p R (scores β p R V) := by
  have h : scores β p R (WilsonDyadicGeometry.gaugeAct g V) = scores β p R V := by
    funext i
    simp only [scores,SU2WilsonAssembly.ScaleTwo.plaquetteAction_gauge]
  rw [h]

/-- Joint payment of the score floor and a fraction of its excess,
together with an upper bound on the positive scores. -/
structure SharedCharge (β : ℝ) (p : ι → Plaquette 4 n) (R : ι → C(ℝ,ℝ)) : Prop where
  joint : ∀ (V : Field n) (U : Field (doubleIndex n)),
    floorSum (1/25) (scores β p R V) + 1/21*((∑ i, scores β p R V i) -
      floorSum (1/25) (scores β p R V)) ≤ 224/225 * classicalAction 4 V U
  pos : ∀ (V : Field n) (U : Field (doubleIndex n)),
    (∑ i, max (scores β p R V i) 0) ≤ 127/10 * classicalAction 4 V U

variable {β : ℝ} {p : ι → Plaquette 4 n} {R : ι → C(ℝ,ℝ)}

/-- Actual first generated Wilson density after changing the selected scores. -/
def firstDensity (h : SharedCharge β p R) (z : ℝ) : C(Field n, ℝ) :=
  coupledDensity n 4 β *
    ⟨fun V => Real.exp (z * β * firstProfile β p R (scores β p R V)),by
      have hc : Continuous (scores β p R) := by unfold scores; fun_prop
      have hf : Continuous (firstProfile β p R) :=
        (restorable_bound (firstCost n) (fun ω => scores β p R ω.2) (firstCost_nonneg n)
          (fun ω => h.joint ω.2 ω.1) (fun ω => h.pos ω.2 ω.1)).1.continuous
      exact (continuous_const.mul (hf.comp hc)).rexp⟩

/-- The exponentially weighted insertion can be a product of
activities with either sign. No bound independent of β on J is used. -/
theorem first_history {β z L : ℝ} (hβ : 0 ≤ β) (hz : z ∈ Set.Icc (0:ℝ) 1)
    (V : Field n) (j : ℕ) (p : ι → Plaquette 4 (doubleIndex (scaleIndex n j)))
    (R : ι → C(ℝ,ℝ)) (h : SharedCharge β p R)
    (J : C(Field (doubleIndex (scaleIndex n j)),ℝ))
    (hJ : ∀ X, |J X| ≤ Real.exp (β * (1/21) * ((∑ i, scores β p R X i) -
       firstProfile β p R (scores β p R X))))
    (cost : ∀ X, J X ≠ 0 → ∀ U, L ≤ classicalAction 4 X U) :
    let W := firstDensity h z
    let Q := W * (1-J)
    |SU2WilsonAveragedChain.density n (4*β) (j+1) W V -
     SU2WilsonAveragedChain.density n (4*β) (j+1) Q V| ≤
      Real.exp (peaks (doubleIndex (scaleIndex n j)) β + peaks n β - (1/100000)*β*L) := by
  intro W
  rw [show (1:ℝ)/100000 = 1 - 99999/100000 by norm_num]
  refine history_on_product hβ V j W J ?_
  intro X
  let f := firstProfile β p R (scores β p R X)
  let g := (∑ i, scores β p R X i) - f
  refine generated_product (f:=z*β*f) (g:=β*(1/21)*g) hβ (by norm_num) X
    (fun U => ?_) (hJ X) (cost X)
  have hh := (restorable_bound (firstCost _) (fun ω => scores β p R ω.2)
    (firstCost_nonneg _) (fun ω => h.joint ω.2 ω.1)
    (fun ω => h.pos ω.2 ω.1)).2.2 (U,X) z hz
  change z*f + 1/21*g ≤ 99999/100000 * classicalAction 4 X U at hh
  linarith only [mul_le_mul_of_nonneg_left hh hβ]

end FirstStep

end ScoreProfile



namespace LocalRetention
open StrongCouplingCrossing (Site step)
variable {n : ℕ}

theorem min_lipschitz {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [Nonempty X] : LipschitzWith 1 (fun f : C(X,ℝ) => ⨅ x, f x) := by
  have h (f g : C(X,ℝ)) : (⨅ x, f x) - ⨅ x, g x ≤ dist f g := by
    rw [sub_le_comm]
    refine le_ciInf fun x => ?_
    have he := ContinuousMap.dist_apply_le_dist (f:=f) (g:=g) x
    rw [Real.dist_eq] at he
    linarith only [ciInf_le (isCompact_range f.continuous).bddBelow x, (abs_le.mp he).2]
  apply LipschitzWith.of_dist_le_mul
  intro f g
  rw [Real.dist_eq,NNReal.coe_one,one_mul]
  have hg := h g f
  rw [dist_comm] at hg
  exact abs_sub_le_iff.mpr ⟨h f g,hg⟩

theorem continuous_energy (q : Item n) : Continuous (fun x : Field n × Field (doubleIndex n) =>
    energy x.1 x.2 q) := by
  cases q with
  | inl p => exact (plaquetteAction p).continuous.comp continuous_snd
  | inr l =>
    have hm := (continuous_mean l).comp
      (continuous_snd (X:=Field n) (Y:=Field (doubleIndex n)))
    have hv := (continuous_apply l).comp
      (continuous_fst (X:=Field n) (Y:=Field (doubleIndex n)))
    have hp := continuous_pairing.comp (hv.prodMk hm)
    have h := (hm.norm.sub hp).const_mul (4:ℝ)
    exact h

/-- Only the specified terms of the first Wilson and kernel action
enter the minimization. The other fine variables are redundant. -/
def liftPrice (J : Finset (Item n)) : C(Field n,ℝ) where
  toFun V := ⨅ U : Field (doubleIndex n), ∑ q ∈ J, energy V U q
  continuous_toFun := by
    let f : C(Field n × Field (doubleIndex n), ℝ) :=
      ⟨fun x => ∑ q ∈ J, energy x.1 x.2 q,continuous_finsetSum _ (fun q _ => continuous_energy q)⟩
    exact min_lipschitz.continuous.comp f.curry.continuous

theorem liftPrice_le (J : Finset (Item n)) (V : Field n) (U : Field (doubleIndex n)) :
    liftPrice J V ≤ ∑ q ∈ J, energy V U q := by
  apply ciInf_le
  exact ⟨0,by rintro _ ⟨W,rfl⟩; exact sum_nonneg fun q _ => energy_nonneg V W q⟩

theorem le_liftPrice (J : Finset (Item n)) (V : Field n) {a : ℝ}
    (h : ∀ U, a ≤ ∑ q ∈ J, energy V U q) : a ≤ liftPrice J V := le_ciInf h

theorem liftPrice_nonneg (J : Finset (Item n)) (V : Field n) : 0 ≤ liftPrice J V :=
  le_liftPrice J V fun U => sum_nonneg fun q _ => energy_nonneg V U q

theorem energy_gauge (g : Site 4 (doubleIndex n) → SU2)
    (V : Field n) (U : Field (doubleIndex n)) (q : Item n) :
    energy (WilsonDyadicGeometry.gaugeAct (fun x => g (doubleSite x)) V)
      (WilsonDyadicGeometry.gaugeAct g U) q = energy V U q := by
  cases q with
  | inl p => exact SU2WilsonAssembly.ScaleTwo.plaquetteAction_gauge p g U
  | inr l =>
    have he : mean (WilsonDyadicGeometry.gaugeAct g U) l =
        frame (g (doubleSite l.1)) (g (doubleSite (l.1+step l.2))) (mean U l) := by
      rw [mean_gauge]; rfl
    simp only [energy,WilsonDyadicGeometry.gaugeAct,he,(frame _ _).norm_map,pairing_frame]

theorem liftPrice_gauge (J : Finset (Item n)) (g : Site 4 n → SU2) (V : Field n) :
    liftPrice J (WilsonDyadicGeometry.gaugeAct g V) = liftPrice J V := by
  have h (k : Site 4 n → SU2) (W : Field n) :
      liftPrice J (WilsonDyadicGeometry.gaugeAct k W) ≤ liftPrice J W := by
    let u : Site 4 (doubleIndex n) → SU2 := Function.extend
      (doubleSite (d := 4) (n := n)) k (fun _ => 1)
    have hu : (fun x => u (doubleSite x)) = k :=
      funext (fun x => doubleSite_injective.extend_apply k (fun _ => 1) x)
    refine le_liftPrice _ _ fun U => ?_
    rw [← hu]
    refine (liftPrice_le J _ (WilsonDyadicGeometry.gaugeAct u U)).trans_eq ?_
    exact sum_congr rfl fun q _ => energy_gauge _ _ _ _
  refine le_antisymm (h g V) ?_
  have hi : WilsonDyadicGeometry.gaugeAct g⁻¹ (WilsonDyadicGeometry.gaugeAct g V) = V := by
    ext1 l
    simp [WilsonDyadicGeometry.gaugeAct,mul_assoc]
  simpa only [hi] using h g⁻¹ (WilsonDyadicGeometry.gaugeAct g V)


/-- The selected middle scores and the supporting terms of the first
energy in one patch. They need not be a partition. -/
structure Patch (n : ℕ) where
  faces : Finset (Plaquette 4 n)
  items : Finset (Item n)

variable (P : Patch n) (β : ℝ) (R : Plaquette 4 n → C(ℝ,ℝ))

def value (A : Finset (Plaquette 4 n)) : C(Field n,ℝ) where
  toFun V := ∑ p ∈ A, R p (β*plaquetteAction p V)
  continuous_toFun := continuous_finsetSum A fun p _ =>
    (R p).continuous.comp (continuous_const.mul (plaquetteAction p).continuous)

def correction (A : Finset (Plaquette 4 n)) : C(Field n,ℝ) where
  toFun V := 21/20 * max (value β R (A ∩ P.faces) V -
    199997/200000*β*liftPrice P.items V) 0
  continuous_toFun := continuous_const.mul
    (((value β R (A ∩ P.faces)).continuous.sub
      (continuous_const.mul (liftPrice P.items).continuous)).max continuous_const)

private theorem correction_apply (A : Finset (Plaquette 4 n)) (V : Field n) :
    correction P β R A V = 21/20 * max (value β R (A ∩ P.faces) V -
      199997/200000*β*liftPrice P.items V) 0 := rfl

theorem correction_gauge (A : Finset (Plaquette 4 n)) (g : Site 4 n → SU2)
    (V : Field n) : correction P β R A (WilsonDyadicGeometry.gaugeAct g V) =
      correction P β R A V := by
  simp only [correction,value,ContinuousMap.coe_mk,liftPrice_gauge,
    SU2WilsonAssembly.ScaleTwo.plaquetteAction_gauge]

/-- Inverting the change cannot introduce a mark outside its patch. -/
theorem correction_support (A : Finset (Plaquette 4 n)) (V : Field n)
    (h : ¬ A ⊆ P.faces) : connected (fun B => correction P β R B V) A = 0 := by
  obtain ⟨p,hp,hn⟩ := not_subset.mp h
  have he (B : Finset (Plaquette 4 n)) : correction P β R (insert p B) V =
      correction P β R B V := by
    have hu : insert p B ∩ P.faces = B ∩ P.faces := by
      ext q
      by_cases eq : q = p <;> simp [eq,hn]
    simp only [correction_apply,hu]
  rw [← insert_erase hp, connected_insert _ (notMem_erase p A)]
  simp [connected, he]

/-- At least five large marks are needed for a positive local correction
when the four-face test holds and all smaller scores fit in the slack.
Both inputs are checked before minimization over the fine field. -/
theorem five_large (A : Finset (Plaquette 4 n)) (V : Field n) (hβ : 0 < β)
    (large : Plaquette 4 n → Prop) [DecidablePred large]
    (four : ∀ B ⊆ A ∩ P.faces, B.card ≤ 4 → ∀ U, value β R B V ≤
      (1-2/100000)*β * ∑ q ∈ P.items, energy V U q)
    (small : ∀ U, value β R ((A ∩ P.faces).filter (fun p => ¬large p)) V ≤
      1/200000*β * ∑ q ∈ P.items, energy V U q)
    (h : correction P β R A V ≠ 0) : 5 ≤ ((A ∩ P.faces).filter large).card := by
  by_contra! hno
  have hl := four _ (filter_subset large (A ∩ P.faces)) (by omega)
  have he : value β R (A ∩ P.faces) V ≤ 199997/200000*β*liftPrice P.items V := by
    rw [← div_le_iff₀' (by positivity : 0 < 199997/200000*β)]
    apply le_liftPrice
    intro U
    rw [div_le_iff₀' (by positivity : 0 < 199997/200000*β)]
    have he := sum_filter_add_sum_filter_not (A ∩ P.faces) large
      (fun p => R p (β * plaquetteAction p V))
    have ht := hl U
    have hu := small U
    simp only [value,ContinuousMap.coe_mk] at ht hu ⊢
    linarith only [he,ht,hu]
  exact h (show 21/20 * max (value β R (A ∩ P.faces) V -
    199997/200000*β*liftPrice P.items V) 0 = 0 by rw [max_eq_right (sub_nonpos.mpr he),mul_zero])

/-- The whole sum of absolute insertions can be priced locally.
Every retained term can be allocated to excess above the fixed floor. -/
theorem correction_le (A : Finset (Plaquette 4 n)) (V : Field n)
    (hβ : 0 < β) (C : ℝ)
    (hc : C ≤ value β R (A ∩ P.faces) V)
    (joint : ∀ U, C + 1/21*(value β R (A ∩ P.faces) V-C) ≤
      224/225*β * ∑ q ∈ P.items, energy V U q) :
    correction P β R A V ≤ value β R (A ∩ P.faces) V-C := by
  rw [correction_apply]
  rw [← ScoreProfile.correction_factor]
  refine ScoreProfile.shared_retention (by norm_num) hc ?_
  rw [← div_le_iff₀' (by positivity : 0 < 199997/200000*β)]
  apply le_liftPrice
  intro U
  rw [div_le_iff₀' (by positivity : 0 < 199997/200000*β)]
  exact (joint U).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num) hβ.le) (sum_nonneg fun q _ => energy_nonneg _ _ q))


variable {κ : Type*} (I : Finset κ) (patch : κ → Patch n) (w : κ → ℝ)

/-- Equal coverage of the selected faces. Extra energy terms near
patch boundaries can be used, up to the stated multiplicity. -/
structure Cover : Prop where
  nonneg : ∀ i ∈ I, 0 ≤ w i
  exact : ∀ p, load I (fun i => (patch i).faces) w p = 1
  price : ∀ q, 199997/200000 * load I (fun i => (patch i).items) w q ≤ 99999/100000

def retained (A : Finset (Plaquette 4 n)) : C(Field n,ℝ) :=
  ∑ i ∈ I, w i • correction (patch i) β R A

theorem retained_gauge (A : Finset (Plaquette 4 n)) (g : Site 4 n → SU2) (V : Field n) :
    retained β R I patch w A (WilsonDyadicGeometry.gaugeAct g V) =
    retained β R I patch w A V := by
  simp only [retained,ContinuousMap.sum_apply,ContinuousMap.smul_apply,correction_gauge]

theorem retained_support (A : Finset (Plaquette 4 n)) (V : Field n)
    (h : ∀ i ∈ I, ¬ A ⊆ (patch i).faces) :
    connected (fun B => retained β R I patch w B V) A = 0 := by
  simp only [connected,retained,ContinuousMap.sum_apply,ContinuousMap.smul_apply,
    smul_eq_mul, mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro i hi
  have he := correction_support (patch i) β R A V (h i hi)
  unfold connected at he
  rw [← mul_zero (w i), ← he, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem Cover.decompose (h : Cover I patch w) (A : Finset (Plaquette 4 n))
    (X : Plaquette 4 n → ℝ) :
    (∑ i ∈ I, w i * ∑ p ∈ A ∩ (patch i).faces, X p) = ∑ p ∈ A, X p := by
  have he (i : κ) : (∑ p ∈ A ∩ (patch i).faces, X p) =
      ∑ p ∈ (patch i).faces, if p ∈ A then X p else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,inter_comm]
  simp_rw [he]
  rw [weighted_sum I (fun i => (patch i).faces) w (fun p => if p ∈ A then X p else 0)]
  simp [h.exact]

theorem Cover.cost (h : Cover I patch w) (V : Field n) (U : Field (doubleIndex n)) :
    199997/200000 * (∑ i ∈ I, w i * liftPrice (patch i).items V) ≤
      99999/100000 * classicalAction 4 V U := by
  have ht := sum_le_sum (s:=I) fun i hi =>
    mul_le_mul_of_nonneg_left (liftPrice_le (patch i).items V U) (h.nonneg i hi)
  refine (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 199997/200000)).trans ?_
  rw [weighted_sum I (fun i => (patch i).items) w (energy V U), ← sum_energy,
    mul_sum,mul_sum]
  apply sum_le_sum
  intro q _
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h.price q) (energy_nonneg _ _ q)

/-- Summing the local price of the corrected change and the allowed
positive restoration. No unmarked interaction has been factored out. -/
theorem restored_cover (hβ : 0 ≤ β) (h : Cover I patch w) (A : Finset (Plaquette 4 n))
    (V : Field n) (U : Field (doubleIndex n)) :
    value β R A V - retained β R I patch w A V + 1/21 * retained β R I patch w A V ≤
      99999/100000 * β * classicalAction 4 V U := by
  have hc (i : κ) (hi : i ∈ I) :
      w i * value β R (A ∩ (patch i).faces) V - w i * correction (patch i) β R A V +
      1/21 * (w i * correction (patch i) β R A V) ≤
      199997/200000*β * (w i * liftPrice (patch i).items V) := by
    rw [correction_apply]
    linarith only [mul_le_mul_of_nonneg_left (le_max_left
      (value β R (A ∩ (patch i).faces) V - 199997/200000*β*liftPrice (patch i).items V) 0)
      (h.nonneg i hi)]
  have hs := sum_le_sum hc
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum, ← mul_sum] at hs
  have he : (∑ i ∈ I, w i * value β R (A ∩ (patch i).faces) V) = value β R A V :=
    h.decompose I patch w A (fun p => R p (β*plaquetteAction p V))
  rw [he] at hs
  simp only [retained,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul]
  linarith only [hs,mul_le_mul_of_nonneg_left (h.cost I patch w V U) hβ]

theorem retained_le (hβ : 0 ≤ β) (h : Cover I patch w) (A : Finset (Plaquette 4 n))
    (V : Field n) :
    retained β R I patch w A V ≤ 21/20 * ∑ p ∈ A, max (R p (β*plaquetteAction p V)) 0 := by
  rw [← h.decompose I patch w A (fun p => max (R p (β*plaquetteAction p V)) 0),mul_sum]
  simp only [retained,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul]
  apply sum_le_sum
  intro i hi
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (h.nonneg i hi)
  simp only [correction,ContinuousMap.coe_mk]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 21/20)
  exact max_le ((sub_le_self _ (mul_nonneg (mul_nonneg (by norm_num) hβ)
    (liftPrice_nonneg _ _))).trans (sum_le_sum fun p _ => le_max_left _ _))
      (sum_nonneg fun p _ => le_max_right _ _)


/-- One spatially local change on the generated density. -/
def patchDensity (A : Finset (Plaquette 4 n)) (z : ℝ) : C(Field n, ℝ) :=
  coupledDensity n 4 β *
    ⟨fun V => Real.exp (z*(value β R A V - retained β R I patch w A V)),by fun_prop⟩

theorem patch_history {β z L : ℝ} (hβ : 0 ≤ β) (hz : z ∈ Set.Icc (0:ℝ) 1)
    (V : Field n) (j : ℕ)
    (R : Plaquette 4 (doubleIndex (scaleIndex n j)) → C(ℝ,ℝ))
    (patch : κ → Patch (doubleIndex (scaleIndex n j))) (h : Cover I patch w)
    (A : Finset (Plaquette 4 (doubleIndex (scaleIndex n j))))
    (J : C(Field (doubleIndex (scaleIndex n j)),ℝ))
    (pos : ∀ X U, (∑ p ∈ A, max (R p (β*plaquetteAction p X)) 0) ≤
      127/10*β*classicalAction 4 X U)
    (hJ : ∀ X, |J X| ≤ Real.exp (1/21 * retained β R I patch w A X))
    (cost : ∀ X, J X ≠ 0 → ∀ U, L ≤ classicalAction 4 X U) :
    let W := patchDensity β R I patch w A z
    let Q := W * (1-J)
    |SU2WilsonAveragedChain.density n (4*β) (j+1) W V -
     SU2WilsonAveragedChain.density n (4*β) (j+1) Q V| ≤
      Real.exp (peaks (doubleIndex (scaleIndex n j)) β + peaks n β - (1/100000)*β*L) := by
  intro W
  rw [show (1:ℝ)/100000 = 1 - 99999/100000 by norm_num]
  refine history_on_product hβ V j W J ?_
  intro X
  let G := retained β R I patch w A X
  let F := value β R A X
  refine generated_product (f:=z*(F-G)) (g:=1/21*G) hβ (by norm_num) X
    (fun U => ?_) (hJ X) (cost X)
  rcases le_total G F with hf|hf
  · exact (add_le_add_left (mul_le_of_le_one_left (sub_nonneg.mpr hf) hz.2) _).trans
      (restored_cover β R I patch w hβ h A X U)
  have hg : G ≤ 21/20 * ∑ p ∈ A, max (R p (β*plaquetteAction p X)) 0 :=
    retained_le β R I patch w hβ h A X
  have hn := sum_nonneg (s:=A) fun p _ => le_max_right (R p (β*plaquetteAction p X)) 0
  linarith only [mul_nonpos_of_nonneg_of_nonpos hz.1 (sub_nonpos.mpr hf),hg,hn,pos X U]


/-- Middle bases in a cube of side N, starting r units before its
reference corner in each direction. -/
def siteBox (n N r : ℕ) : Finset (Site 4 n) :=
  univ.image (fun v : Fin 4 → Fin N => fun j => ((v j).val : ZMod (n+3)) - r)

theorem siteBox_card (n N r : ℕ) (hN : N ≤ n+3) : (siteBox n N r).card = N^4 := by
  have hi : Function.Injective (fun v : Fin 4 → Fin N =>
      fun j => ((v j).val : ZMod (n+3)) - r) := by
    intro v u he
    funext j
    have hh := congrArg ZMod.val (sub_left_injective (congrFun he j))
    apply Fin.ext
    simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt ((v j).isLt.trans_le hN),
      Nat.mod_eq_of_lt ((u j).isLt.trans_le hN)] using hh
  rw [siteBox,card_image_of_injective _ hi,card_univ]
  simp

def itemBase : Item n → Site 4 n
  | .inl p => fun j => halfCoordinate n (p.1 j)
  | .inr l => l.1

def cubes (n N r : ℕ) (x : Site 4 n) : Patch n where
  faces := univ.filter (fun p => p.1-x ∈ siteBox n N 0)
  items := univ.filter (fun q => itemBase q-x ∈ siteBox n (N+2*r) r)

theorem translates_card (a : Site 4 n) (S : Finset (Site 4 n)) :
    (univ.filter fun x => a-x ∈ S).card = S.card := by
  have he : (univ.filter fun x => a-x ∈ S) = S.image (fun y => a-y) := by
    ext x
    simp only [mem_filter,mem_univ,true_and,mem_image]
    refine ⟨fun h => ⟨a-x,h,sub_sub_cancel _ _⟩,?_⟩
    rintro ⟨y,hy,rfl⟩
    simpa only [sub_sub_cancel] using hy
  rw [he,card_image_of_injective _ (fun _ _ h => sub_right_injective h)]

/-- Choose the patch size before the torus. This concrete choice pays
for every term in the enlarged cube, including the boundary padding. -/
theorem cubes_cover (n N r : ℕ) (hN : 0 < N) (hr : 2000000*r ≤ N)
    (hside : N+2*r ≤ n+3) :
    Cover univ (cubes n N r) (fun _ => 1/(N:ℝ)^4) := by
  have hp : (0:ℝ) < N := by exact_mod_cast hN
  constructor
  · intro _ _; positivity
  · intro p
    have he (x : Site 4 n) : p ∈ (cubes n N r x).faces ↔ p.1-x ∈ siteBox n N 0 := by
      simp [cubes]
    simp only [load, he,sum_const,nsmul_eq_mul,translates_card,
      siteBox_card n N 0 (by omega)]
    push_cast
    field_simp
  · intro q
    have he (x : Site 4 n) :
        q ∈ (cubes n N r x).items ↔ itemBase q-x ∈ siteBox n (N+2*r) r := by
      simp [cubes]
    simp only [load,he,sum_const,nsmul_eq_mul,translates_card,siteBox_card _ _ _ hside]
    push_cast
    have hh : 2000000*(r:ℝ) ≤ N := by exact_mod_cast hr
    have ha := pow_le_pow_left₀ (by positivity : 0 ≤ (N:ℝ)+2*r)
      (by linarith only [hh] : (N:ℝ)+2*r ≤ 1000001/1000000*N) 4
    field_simp
    linarith only [ha, pow_nonneg hp.le 4]

/-- Size of the layer of thickness four on either side of the
interior. The worst size relative to the interior occurs at N = 16. -/
theorem boundary_growth {N : ℝ} (hN : 16 ≤ N) :
    (N+4)^4 - (N-4)^4 ≤ 108 / N * (N-4)^4 := by
  have hn : 0 < N := by linarith
  have h₁ := pow_le_pow_left₀ (by positivity : 0 ≤ 3/4*N)
    (by linarith : 3/4*N ≤ N-4) 4
  have h₂ := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 16) hN 2) (sq_nonneg N)
  rw [div_mul_eq_mul_div, le_div_iff₀ hn]
  linarith only [h₁,h₂,pow_nonneg hn.le 4]

/-- Index the translates by their interior corner. The cut box itself
starts two units earlier, its outer neighborhood four units earlier. -/
def collar (n N : ℕ) : Finset (Site 4 n) :=
  siteBox n (N+4) 4 \ siteBox n (N-4) 0

theorem interior_subset {N : ℕ} :
    siteBox n (N-4) 0 ⊆ siteBox n (N+4) 4 := by
  intro z hz
  obtain ⟨v, _, rfl⟩ := mem_image.mp hz
  refine mem_image.mpr ⟨fun i => ⟨(v i).val+4, by have := (v i).isLt; omega⟩, mem_univ _, ?_⟩
  funext i
  simp

theorem collar_bound {N : ℕ} (hN : 16 ≤ N) (hs : N+4 ≤ n+3) :
    ((collar n N).card : ℝ) ≤ 108 / N * ((N:ℝ)-4)^4 := by
  have hh : 16 ≤ (N:ℝ) := by exact_mod_cast hN
  rw [collar,card_sdiff_of_subset interior_subset,
    siteBox_card _ _ _ hs,siteBox_card _ _ _ (by omega),
    Nat.cast_sub (Nat.pow_le_pow_left (by omega) _)]
  push_cast [Nat.cast_sub (by omega : 4 ≤ N)]
  exact boundary_growth hh

def windowSum (W : Finset (Site 4 n)) (F : Site 4 n → ℝ) (x : Site 4 n) :=
  ∑ y ∈ W, F (x+y)

theorem sum_windows (W : Finset (Site 4 n)) (F : Site 4 n → ℝ) :
    ∑ x, windowSum W F x = W.card * ∑ x, F x := by
  unfold windowSum
  rw [sum_comm]
  have hh (y : Site 4 n) : ∑ x, F (x+y) = ∑ x, F x :=
    Equiv.sum_comp (Equiv.addRight y) F
  simp_rw [hh]
  simp

/-- Sum the boundary estimates over all cuts of a torus. Here E is
the original energy per cell, L the per-cell link cost and B the
energy at boundary cells of the cut with interior corner x.
Both directions of local comparison enter this estimate. -/
theorem sum_collar_energy {N : ℕ} (hN : 16 ≤ N) (hs : N+4 ≤ n+3)
    {E L : Site 4 n → ℝ} {B : Site 4 n → Site 4 n → ℝ}
    (hE : ∀ x, 0 ≤ E x)
    (hL : ∀ x, L x ≤ 2^40 * windowSum (siteBox n 5 2) E x)
    (hB : ∀ x, ∀ y ∈ collar n N, B x (x+y) ≤
      2^40 * windowSum (siteBox n 5 2) L (x+y)) :
    ∑ x, windowSum (collar n N) (B x) x ≤
      ((N:ℝ)-4)^4 * (2^106 / N) * ∑ x, E x := by
  let W := siteBox n 5 2
  have hw : (W.card : ℝ) = 5^4 := by
    rw [show W.card = 5^4 from siteBox_card _ _ _ (by omega)]
    norm_num
  have hl : ∑ x, L x ≤ 2^40 * (5^4 * ∑ x, E x) := by
    calc
      _ ≤ ∑ x, 2^40 * windowSum W E x := sum_le_sum fun x _ => hL x
      _ = _ := by rw [← mul_sum,sum_windows,hw]
  have hn : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have he := sum_nonneg (s := univ) (fun x _ => hE x)
  calc
    _ ≤ ∑ x, 2^40 * windowSum (collar n N) (windowSum W L) x := by
      apply sum_le_sum
      intro x _
      unfold windowSum
      rw [mul_sum]
      exact sum_le_sum (hB x)
    _ = 2^40 * ((collar n N).card * (5^4 * ∑ x, L x)) := by
      rw [← mul_sum,sum_windows,sum_windows,hw]
    _ ≤ 2^40 * (108 / (N:ℝ) * (N-4 : ℝ)^4 * (5^4 * (2^40 * (5^4 * ∑ x, E x)))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hc : 0 ≤ ((collar n N).card : ℝ) := Nat.cast_nonneg _
      have h₅ : 0 ≤ (5:ℝ)^4 := by norm_num
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl h₅) hc).trans
        (mul_le_mul_of_nonneg_right (collar_bound hN hs)
          (mul_nonneg h₅ (mul_nonneg (by norm_num) (mul_nonneg h₅ he))))
    _ = ((N:ℝ)-4)^4 * ((108*5^8*2^80) / N) * (∑ x, E x) := by ring
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by norm_num) hn.le)
          (by positivity)) he

/-- If the retained score in every interior is controlled by the
energy of its cut, the full signed score is controlled up to a
uniform boundary error. No positivity of the score is required. -/
theorem periodic_comparison {N : ℕ} (hN : 16 ≤ N) (hs : N+4 ≤ n+3)
    {χ : ℝ} (hχ : 0 ≤ χ) {E L Y : Site 4 n → ℝ} {B : Site 4 n → Site 4 n → ℝ}
    (hE : ∀ x, 0 ≤ E x)
    (hL : ∀ x, L x ≤ 2^40 * windowSum (siteBox n 5 2) E x)
    (hB : ∀ x, ∀ y ∈ collar n N, B x (x+y) ≤
      2^40 * windowSum (siteBox n 5 2) L (x+y))
    (hcut : ∀ x, windowSum (siteBox n (N-4) 0) Y x ≤
      χ * (windowSum (siteBox n (N-4) 0) E x + windowSum (collar n N) (B x) x)) :
    ∑ x, Y x ≤ (1+2^106 / N)*χ*∑ x, E x := by
  have hn : 4 < (N:ℝ) := by exact_mod_cast (by omega : 4 < N)
  have hc : ((siteBox n (N-4) 0).card : ℝ) = ((N:ℝ)-4)^4 := by
    rw [siteBox_card _ _ _ (by omega)]
    push_cast [Nat.cast_sub (by omega : 4 ≤ N)]
    rfl
  have h := sum_le_sum (s := univ) (fun x _ => hcut x)
  rw [← mul_sum, sum_add_distrib, sum_windows, sum_windows, hc] at h
  apply le_of_mul_le_mul_left _ (pow_pos (sub_pos.mpr hn) 4)
  refine h.trans ?_
  have hb := sum_collar_energy hN hs hE hL hB
  refine (mul_le_mul_of_nonneg_left (add_le_add_right hb _) hχ).trans ?_
  exact le_of_eq (by ring)

end LocalRetention

end Mettapedia.QuantumTheory.YangMills.WilsonCollectiveResponse
