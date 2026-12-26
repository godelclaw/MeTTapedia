import Mettapedia.QuantumTheory.YangMills.CenteredCellPrecision

/-!
# Quadratic precision at an arbitrary repeated copy

Work with two-sided curves through the copied configuration. The
direction in each free link is measured in quaternion units. Each
constraint uses only its three imaginary components. The normalization
of the mean is kept in the discrepancy up to taking the limit.
-/

set_option autoImplicit false
noncomputable section

open Filter Finset
open scoped Classical Topology Quaternion

namespace Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.CellGauge

open CenteredConnectors CenteredWords CenteredTileBound CenteredTileBound.Exchange
open SU2WilsonBlockPilot (SU2)
open SU2WilsonCoordinates (quaternion quaternion_one quaternion_mul norm_quaternion
  normSq_quaternion vectorCLM vectorL realCLM vectorCLM_apply realCLM_apply)
open SU2WilsonAveragedLinearization (quaternion_inv_star)

private theorem slope_sq {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {f : ℝ → H} (h : DifferentiableAt ℝ f 0) :
    Tendsto (fun t => ‖f t - f 0‖^2 / t^2) (𝓝[≠] (0:ℝ)) (𝓝 (‖deriv f 0‖^2)) := by
  simpa only [zero_add,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,inv_pow,
    inv_mul_eq_div] using h.hasDerivAt.tendsto_slope_zero.norm.pow 2

def speed (f : ℝ → ℍ) : ℝ := ‖deriv (fun t => vectorCLM (f t)) 0‖^2

private theorem speed_limit {f : ℝ → ℍ} (h : DifferentiableAt ℝ f 0) (h0 : f 0 = 1) :
    Tendsto (fun t => 2 * (‖f t‖ - (f t).re) / t^2) (𝓝[≠] (0:ℝ)) (𝓝 (speed f)) := by
  have hd : DifferentiableAt ℝ (fun t => vectorCLM (f t)) 0 :=
    (vectorCLM.differentiableAt.comp _ h)
  have hc : ContinuousAt (fun t => (‖f t‖ + realCLM (f t))/2) 0 :=
    (h.continuousAt.norm.add (realCLM.continuous.continuousAt.comp h.continuousAt)).div_const _
  have hb : Tendsto (fun t => (‖f t‖ + (f t).re)/2) (𝓝[≠] (0:ℝ)) (𝓝 1) := by
    have he := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
    norm_num [h0] at he
    exact he
  have he (q : ℍ) : ‖vectorCLM q‖^2 = (‖q‖ + q.re)/2 * (2*(‖q‖ - q.re)) := by
    have hu : ‖q‖^2 = q.re^2 + ‖vectorCLM q‖^2 := by
      rw [pow_two, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def',
        vectorCLM_apply, EuclideanSpace.real_norm_sq_eq]
      simp [vectorL,Fin.sum_univ_three]
      ring
    nlinarith
  have hz : vectorCLM (f 0) = 0 := by rw [h0]; ext i; fin_cases i <;> simp [vectorL]
  have hw := (slope_sq hd).div hb one_ne_zero
  rw [div_one] at hw
  refine hw.congr' ?_
  filter_upwards [hb.eventually_ne one_ne_zero] with t ht
  simp only [Pi.div_apply,hz,sub_zero,he]
  rw [mul_div_assoc, mul_div_cancel_left₀ _ ht]

variable {n : Axis → ℕ} {k : ℕ}

def Smooth (U : ℝ → Field (Box n) SU2) : Prop :=
  ∀ l, DifferentiableAt ℝ (fun t => quaternion (U t l)) 0

variable {U : ℝ → Field (Box n) SU2}

theorem Smooth.read (h : Smooth U) (x : Box n) (a : WilsonPathDispersion.Letter) :
    DifferentiableAt ℝ (fun t => quaternion (CenteredWords.read (unit n) (U t) x a)) 0 := by
  rcases a with ⟨i,_|_⟩
  · exact h _
  · simp only [CenteredWords.read,ite_true,quaternion_inv_star]
    exact (h _).star

theorem Smooth.run (h : Smooth U) (x : Box n) (w : WilsonPathDispersion.Word) :
    DifferentiableAt ℝ (fun t => quaternion (CenteredWords.run (unit n) (U t) x w)) 0 := by
  induction w generalizing x with
  | nil => simp only [CenteredWords.run]; fun_prop
  | cons a w ih =>
    simp only [CenteredWords.run, quaternion_mul]
    exact (h.read x a).mul (ih _)

theorem Smooth.face (h : Smooth U) (x : Box n) (i j : Axis) :
    DifferentiableAt ℝ (fun t =>
      quaternion (SU2CenteredBlock.face (unit n) (U t) x (i,false) (j,false))) 0 := by
  simp only [SU2CenteredBlock.face, quaternion_mul, quaternion_inv_star]
  exact (((h.read x _).mul (h.read _ _)).mul (h.read _ _).star).mul (h.read _ _).star

theorem Smooth.mean (h : Smooth U) (k : ℕ) (x : Box n) (i : Axis) :
    DifferentiableAt ℝ (fun t => SU2CenteredBlock.mean (unit n) k (U t) x (i,false)) 0 := by
  unfold SU2CenteredBlock.mean WilsonCenteredPaths.average
  change DifferentiableAt ℝ (((#(paths k) : ℝ)⁻¹) • (fun t =>
    ∑ p ∈ paths k, quaternion (path (unit n) k (U t) x (i,false) p))) 0
  apply DifferentiableAt.const_smul
  apply DifferentiableAt.fun_sum
  intro l _
  simp only [path, quaternion_mul, quaternion_inv_star]
  exact ((h.run _ _).mul (h.run _ _)).mul (h.run _ _).star

variable [∀ i, NeZero (n i)]

def kineticOn (S : Finset (Box n × Axis)) (U : ℝ → Field (Box n) SU2) :=
  ∑ l ∈ S, ‖deriv (fun t => quaternion (U t l)) 0‖^2

def kinetic (U : ℝ → Field (Box n) SU2) :=
  ∑ x, ∑ i, ‖deriv (fun t => quaternion (U t (x,i))) 0‖^2

def curvature (S : Mask n) (U : ℝ → Field (Box n) SU2) :=
  ∑ x, ∑ i, ∑ j, if S x i j then speed (fun t =>
    quaternion (face (unit n) (U t) x (i,false) (j,false))) else 0

def driftOn (S : Finset (Box n × Axis)) (U : ℝ → Field (Box (dilate k n)) SU2)
    (V : ℝ → Field (Box n) SU2) :=
  ∑ l ∈ S, speed (fun t => quaternion (V t l) * star ((rectangle k n).center (U t) l))

def drift (U : ℝ → Field (Box (dilate k n)) SU2) (V : ℝ → Field (Box n) SU2) :=
  driftOn univ U V

omit [∀ i, NeZero (n i)] in
theorem Smooth.mass_limit_on (h : Smooth U) (S : Finset (Box n × Axis)) :
    Tendsto (fun t => (∑ l ∈ S, gap (U t l) (U 0 l)^2) / t^2)
      (𝓝[≠] (0:ℝ)) (𝓝 (kineticOn S U)) := by
  simp only [kineticOn,gap,sum_div]
  exact tendsto_finsetSum _ fun l _ => slope_sq (h l)

theorem Smooth.mass_limit (h : Smooth U) :
    Tendsto (fun t => mass (U t) (U 0) / t^2) (𝓝[≠] (0:ℝ)) (𝓝 (kinetic U)) := by
  simpa only [kinetic,mass,kineticOn,Fintype.sum_prod_type] using h.mass_limit_on univ

theorem Smooth.energy_limit (h : Smooth U) {S : Mask n}
    (hs : ∀ x i j, S x i j → front (U 0) x i j = 0) :
    Tendsto (fun t => energy S (U t) / t^2) (𝓝[≠] (0:ℝ)) (𝓝 (curvature S U)) := by
  simp only [curvature,energy,charge,sum_div]
  refine tendsto_finsetSum _ fun x _ => tendsto_finsetSum _ fun i _ =>
    tendsto_finsetSum _ fun j _ => ?_
  by_cases hx : S x i j
  · simp only [hx, ↓reduceIte]
    let f := fun t => quaternion (SU2CenteredBlock.face (unit n) (U t) x (i,false) (j,false))
    have hz : f 0 = 1 := by
      simpa only [front,curve,gap,quaternion_one,norm_eq_zero,sub_eq_zero] using hs x i j hx
    refine (speed_limit (h.face x i j) hz).congr' (Eventually.of_forall fun t => ?_)
    simp only [front,curve,gap,quaternion_one,norm_quaternion,norm_sub_sq_real,
      norm_one, Quaternion.inner_def, star_one, mul_one]
    ring
  · simpa only [hx,↓reduceIte,zero_div] using
      (tendsto_const_nhds (x := (0:ℝ)) (f := 𝓝[≠] (0:ℝ)))

omit [∀ i, NeZero (n i)] in
theorem Smooth.noise_limit_on {V : ℝ → Field (Box n) SU2}
    {X : ℝ → Field (Box (dilate k n)) SU2}
    (h : Smooth V) (hx : Smooth X)
    {S : Finset (Box n × Axis)} (h0 : ∀ l ∈ S, (rectangle k n).center (X 0) l = quaternion (V 0 l)) :
    Tendsto (fun t => linkNoise (X t) (V t) S / t^2)
      (𝓝[≠] (0:ℝ)) (𝓝 (driftOn S X V)) := by
  simp only [driftOn,linkNoise,sum_div]
  refine tendsto_finsetSum _ fun l hl => ?_
  let f := fun t => quaternion (V t l) * star ((rectangle k n).center (X t) l)
  have hc : DifferentiableAt ℝ f 0 :=
    (h l).mul (hx.mean k (anchor k n l.1) l.2).star
  have he : f 0 = 1 := by
    unfold f
    rw [h0 l hl,Quaternion.self_mul_star,normSq_quaternion]
    simp
  refine (speed_limit hc he).congr' (Eventually.of_forall fun t => ?_)
  simp only [f, SU2WilsonForwardNoise.square, SU2WilsonAveragedKernel.pairing_eq_re,
    norm_mul, norm_quaternion, one_mul, norm_star]

theorem Smooth.noise_limit {V : ℝ → Field (Box n) SU2}
    {X : ℝ → Field (Box (dilate k n)) SU2}
    (h : Smooth V) (hx : Smooth X) (h0 : X 0 = copy k (V 0)) :
    Tendsto (fun t => linkNoise (X t) (V t) univ / t^2)
      (𝓝[≠] (0:ℝ)) (𝓝 (drift X V)) := by
  exact h.noise_limit_on hx (fun l _ => by rw [h0,center_copy])

/-- Every variable is a curve in its own link space. Keeping any
additional links constant is allowed. At zero each preceding field
is the copy of the one above it. The final field is held throughout. -/
inductive Variation (k : ℕ) : ℕ → ∀ {n : Axis → ℕ}, (ℝ → Field (Box n) SU2) →
    Mask n → ℝ → ℝ → Prop where
  | stop {n : Axis → ℕ} (V : Field (Box n) SU2) :
      Variation k 0 (fun _ => V) (fun _ _ _ => False) 0 0
  | step {n : Axis → ℕ} [∀ i, NeZero (n i)] {m : ℕ}
      {X : ℝ → Field (Box (dilate k n)) SU2} {V : ℝ → Field (Box n) SU2}
      {S : Mask n} {N D : ℝ} {r : Box n → Rank}
      (hr : ∀ t, Rooted k r (X t)) (hx : Smooth X) (h0 : X 0 = copy k (V 0))
      (h : Variation k m V S N D) :
      Variation k (m+1) X (liftMask k S) (drift X V + N) (kinetic X + D)

variable {m : ℕ} {S : Mask n} {N D : ℝ}

omit [∀ i, NeZero (n i)] in
theorem Variation.smooth (h : Variation k m U S N D) : Smooth U := by
  cases h with
  | stop => intro l; exact differentiableAt_const _
  | step _ hx => exact hx

omit [∀ i, NeZero (n i)] in
theorem Variation.bundle (h : Variation k m U S N D) :
    ∃ B C : ℝ → ℝ, (∀ t, Bundle k m (U t) (U 0) S (B t) (C t)) ∧
      Tendsto (fun t => B t / t^2) (𝓝[≠] (0:ℝ)) (𝓝 N) ∧
      Tendsto (fun t => C t / t^2) (𝓝[≠] (0:ℝ)) (𝓝 D) := by
  induction h with
  | stop V =>
    exact ⟨0,0,fun _ => Bundle.stop V, by simp, by simp⟩
  | @step n hn m X V S N D r hr hx h0 h ih =>
    obtain ⟨B,C,hb,hN,hD⟩ := ih
    refine ⟨fun t => linkNoise (X t) (V t) univ + B t,
      fun t => mass (X t) (X 0) + C t, fun t => ?_,?_,?_⟩
    · rw [h0]
      exact Bundle.step (hr t) (hb t)
    · simp only [add_div]
      exact (h.smooth.noise_limit hx h0).add hN
    · simp only [add_div]
      exact hx.mass_limit.add hD

/-- Uniform in the periods, retained field and choice of frozen links.
The face term sums both orders and the kernel term uses the imaginary
part of the raw discrepancy without a factor of two. -/
theorem Variation.coercive (h : Variation k m U S N D) :
    D ≤ groupPrice k ^ m * (curvature S U + N) := by
  obtain ⟨B,C,hb,hN,hD⟩ := h.bundle
  have he := h.smooth.energy_limit (hb 0).zero
  refine le_of_tendsto_of_tendsto' hD (tendsto_const_nhds.mul (he.add hN)) fun t => ?_
  simpa only [mul_div_assoc,add_div] using
    (div_le_div_of_nonneg_right (hb t).coercive (sq_nonneg t))

/-- The factor on the face sum is half the direct allocation because
both orders occur. A discrepancy row scaled by two gives weight four. -/
theorem Variation.direct (h : Variation k m U S N D) {d σ : ℝ} (hd : 0 ≤ d) (hs : 0 ≤ σ) :
    min (d/2) σ / (groupPrice k ^ m) * D ≤ d/2 * curvature S U + σ * N := by
  obtain ⟨B,C,hb,hN,hD⟩ := h.bundle
  have hn : 0 ≤ N := ge_of_tendsto' hN (fun t => div_nonneg (hb t).nonneg.1 (sq_nonneg _))
  have he : 0 ≤ curvature S U := ge_of_tendsto' (h.smooth.energy_limit (hb 0).zero)
    (fun t => div_nonneg (energy_nn _ _) (sq_nonneg _))
  have hw : 0 < groupPrice k ^ m := zero_lt_one.trans_le (one_le_pow₀ (groupPrice_one _))
  refine (mul_le_mul_of_nonneg_left h.coercive (by positivity :
    0 ≤ min (d/2) σ / (groupPrice k ^ m))).trans ?_
  rw [← mul_assoc, div_mul_cancel₀ _ hw.ne', mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) he)
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hn)

open SU2WilsonCoordinates (Vector expChart expChart_zero imaginary norm_imaginary)

def turn (V : Field (Box n) SU2) (u : Box n × Axis → Vector) (t : ℝ) :=
  fun l => expChart (t • u l) * V l

omit [∀ i, NeZero (n i)] in
theorem turn_deriv (V : Field (Box n) SU2) (u : Box n × Axis → Vector) (l : Box n × Axis) :
    HasDerivAt (fun t => quaternion (turn V u t l)) (imaginary (u l) * quaternion (V l)) 0 := by
  simp only [turn,quaternion_mul]
  exact (SU2WilsonAveragedHessian.hasDerivAt_expChart (u l)).mul_const _

theorem kinetic_turn (V : Field (Box n) SU2) (u : Box n × Axis → Vector) :
    kinetic (turn V u) = ∑ x, ∑ i, ‖u (x,i)‖^2 := by
  simp only [kinetic,(turn_deriv V u _).deriv,norm_mul,norm_imaginary,norm_quaternion,mul_one]

/-- Every assignment of left tangents off the fixed trees is realized.
The assignment may also vanish on an arbitrary subset of free links. -/
theorem Variation.rotate (h : Variation k m U S N D) {r : Box n → Rank}
    (u : Box (dilate k n) × Axis → Vector)
    (hu : ∀ (x : Box n) z, z ∈ tile k → ∀ i, z i < (k:ℤ) →
      (∀ j, r x i < r x j → z j = 0) → u (point k n x z,i) = 0) :
    let X := turn (copy k (U 0)) u
    Variation k (m+1) X (liftMask k S) (drift X U + N)
      ((∑ x, ∑ i, ‖u (x,i)‖^2) + D) := by
  rw [← kinetic_turn (copy k (U 0)) u]
  refine .step (r := r) ?_ (fun l => (turn_deriv _ _ l).differentiableAt) ?_ h
  · intro t x z hz i hi hj
    rw [turn,hu x z hz i hi hj,smul_zero,expChart_zero,one_mul]
    exact copy_rooted _ k r x z hz i hi hj
  · funext l
    simp [turn]

end Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.CellGauge
