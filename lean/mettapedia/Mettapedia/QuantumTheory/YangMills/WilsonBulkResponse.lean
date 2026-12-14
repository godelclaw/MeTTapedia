import Mettapedia.QuantumTheory.YangMills.WilsonConnectedResponse

/-!
# Bulk Wilson response and retained large fields

The scalar estimates use the one-plaquette stationary energy in angular
coordinates. The finite Poisson trial and its error bounds are separate
inputs. The integral identities here use the original conditional law,
including the normalization at the retained field.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Finset MeasureTheory
open scoped Classical InnerProductSpace
namespace Mettapedia.QuantumTheory.YangMills.WilsonBulkResponse

open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonBlockPilot
open SU2WilsonAveragedBlock SU2WilsonAveragedKernel SU2WilsonAveragedFixedRoot
open SU2WilsonAveragedFiniteEnergy WilsonSignedPatch WilsonRadialResponse
open WilsonConnectedResponse
open WilsonBlockElimination (expectation normalizedLaw integral_normalizedLaw)

section Stationary

/-- The measured flux variance lies in an interval of width the
squared residual. The trial is a curl and its complementary part is
orthogonal to curls. -/
theorem hodge_interval {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F p w c : E) (ho : ⟪F-p,p-w⟫_ℝ = 0) (hw : ⟪F-p,w⟫_ℝ = 0)
    (hc : ⟪c,p-w⟫_ℝ = 0) :
    ‖p‖^2 ∈ Set.Icc (2*⟪F,w⟫_ℝ - ‖w‖^2)
      (2*⟪F,w⟫_ℝ - ‖w‖^2 + ‖F-w-c‖^2) := by
  have he : ‖p-w‖^2 = ‖p‖^2 - (2*⟪F,w⟫_ℝ - ‖w‖^2) := by
    rw [norm_sub_sq_real]
    rw [inner_sub_left] at hw
    linarith
  have h : ‖F-w-c‖^2 = ‖F-p-c‖^2 + ‖p-w‖^2 := by
    rw [show F-w-c = (F-p-c)+(p-w) by abel, norm_add_sq_real,
      inner_sub_left, ho, hc]
    ring
  exact ⟨by linarith [sq_nonneg ‖p-w‖], by linarith [sq_nonneg ‖F-p-c‖]⟩

/-- Reversion from squared angle to 1-cos(angle), through degree five.
Here a is the inverse variance. -/
def jet (a b c d e : ℝ) : Fin 5 → ℝ :=
  ![a, a/6+4*b, 2*a/45+4*b/3+8*c, a/70+7*b/15+4*c+16*d,
    8*a/1575+164*b/945+26*c/15+32*d/3+32*e]

/-- Product of zero-constant Taylor series, with entry zero the
coefficient of the linear term. -/
def mulJet (p q : Fin 5 → ℝ) : Fin 5 → ℝ :=
  ![0, p 0*q 0, p 0*q 1+p 1*q 0,
    p 0*q 2+p 1*q 1+p 2*q 0,
    p 0*q 3+p 1*q 2+p 2*q 1+p 3*q 0]

def substitute (a b c d e : ℝ) (p : Fin 5 → ℝ) : Fin 5 → ℝ :=
  let q := mulJet p p
  let u := mulJet p q
  let v := mulJet p u
  let w := mulJet p v
  fun k => a*p k+b*q k+c*u k+d*v k+e*w k

def squaredAngle : Fin 5 → ℝ := ![2,1/3,4/45,1/35,16/1575]

theorem angle_reversion :
    substitute (1/2) (-1/24) (1/720) (-1/40320) (1/3628800) squaredAngle =
      ![1,0,0,0,0] := by
  ext i
  fin_cases i <;> norm_num [substitute, mulJet, squaredAngle]

theorem stationary_substitution (a b c d e : ℝ) :
    substitute (a/2) b c d e squaredAngle = jet a b c d e := by
  ext i
  fin_cases i <;> simp [substitute, mulJet, squaredAngle, jet] <;> ring

/-- Eliminate the unknown order-seven response from the order-ten
energy using the two lower stationary equations. The terms k and l
are the first and second variations paired with the cubic and
quintic shifts. -/
theorem stationary_tenth {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v u w : E) (k l : E →ₗ[ℝ] ℝ)
    (hk : k w = -⟪v,w⟫_ℝ) (hl : l u = -⟪u,u⟫_ℝ)
    (c : ℝ) :
    c + ⟪v,w⟫_ℝ + ‖u‖^2/2 + k w + l u = c - ‖u‖^2/2 := by
  rw [hk,hl,real_inner_self_eq_norm_sq]
  ring

theorem bulk_sign {a b c d e : ℝ}
    (ha : a ∈ Set.Icc (20000/24697 : ℝ) (50000/61741))
    (hb : b ∈ Set.Icc (-1287/10^6 : ℝ) (-1198/10^6))
    (hc : c ∈ Set.Icc (-126/10^7 : ℝ) (35/10^7))
    (hd : |d| ≤ 25/10^7) (he : |e| ≤ 58/10^8) :
    let j := jet a b c d e
    80981/10^5 ≤ j 0 ∧ 12982/10^5 ≤ j 1 ∧ 34174/10^6 ≤ j 2 ∧
    10877/10^6 ≤ j 3 ∧ j 4 ∈ Set.Ioo (382/10^5 : ℝ) (396/10^5) := by
  simp [jet] at *
  rw [abs_le] at hd he
  constructor
  · linarith
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

def quarticFloor (y : ℝ) :=
  80981/10^5*y + 12982/10^5*y^2 + 34174/10^6*y^3 + 10877/10^6*y^4

/-- An upper polynomial in the squared angle, evaluated on a compact trial. -/
def trialCost (t : ℝ) := 405156/10^6*t - 12848/10^7*t^2 + 1983/10^9*t^3

def angleMajorant (y : ℝ) :=
  2*y + y^2/3 + 4*y^3/45 + y^4/35 + 105251/10^6*y^5

/-- The trial cost at any allowed angle leaves enough clearance to
use the third moment of the positive tilt against the unconditioned
marginal. The angular series bound is supplied separately. -/
theorem three_clearance {t y : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 10)
    (hy : y ∈ Set.Icc (0:ℝ) 2) (hm : t ≤ angleMajorant y) :
    2 * trialCost t + y/500 ≤ 3 * quarticFloor y := by
  have h0 := hy.1
  have h1 := ht.1
  have hu := mul_le_mul_of_nonneg_right ht.2 (sq_nonneg t)
  unfold angleMajorant at hm
  unfold trialCost quarticFloor
  by_cases h : y ≤ 1
  · have h2 := mul_le_mul_of_nonneg_right h h0
    have h3 := mul_le_mul_of_nonneg_right h (sq_nonneg y)
    have h4 := mul_le_mul_of_nonneg_right h (show 0 ≤ y^3 by positivity)
    have h5 := mul_le_mul_of_nonneg_right h (show 0 ≤ y^4 by positivity)
    linarith only [hm, hu, h0, h2, h3, h4, h5, sq_nonneg t, sq_nonneg y, show 0 ≤ y^3 by positivity, show 0 ≤ y^4 by positivity]
  · have h2 := mul_le_mul_of_nonneg_right hy.2 h0
    have h3 := mul_le_mul_of_nonneg_right hy.2 (sq_nonneg y)
    have h4 := mul_le_mul_of_nonneg_right hy.2 (show 0 ≤ y^3 by positivity)
    have h5 := mul_le_mul_of_nonneg_right hy.2 (show 0 ≤ y^4 by positivity)
    have hn := mul_nonneg (sub_nonneg.mpr (le_of_not_ge h)) (sub_nonneg.mpr hy.2)
    linarith only [hm, hu, h0, h2, h3, h4, h5, hn, sq_nonneg (t-10)]

end Stationary

section SmallSupports

open CompactTransferGap.IntegralKernel (integrable_continuous_fun)

variable {ι : Type*}

/-- Charge the entire simultaneous change to separate third moments.
Uses no independence of incident faces. -/
theorem sum_charge (S : Finset ι) (hS : S.card ≤ 3) (f : ι → ℝ) :
    Real.exp (∑ i ∈ S, f i) ≤ 1 + ∑ i ∈ S, Real.exp (3 * f i) := by
  by_cases hn : S.Nonempty
  · obtain ⟨i, hi, hmax⟩ := S.exists_max_image f hn
    have hu : ∑ j ∈ S, f j ≤ S.card * f i := by
      simpa using sum_le_sum hmax
    by_cases h : 0 ≤ f i
    · have hp : (S.card : ℝ) ≤ 3 := by exact_mod_cast hS
      have hh := Real.exp_le_exp.mpr (hu.trans (mul_le_mul_of_nonneg_right hp h))
      exact hh.trans ((single_le_sum (f := fun j => Real.exp (3*f j))
        (fun _ _ => Real.exp_nonneg _) hi).trans (le_add_of_nonneg_left zero_le_one))
    · have hp : S.card * f i ≤ (0:ℝ) :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge h)
      exact (Real.exp_le_one_iff.mpr (hu.trans hp)).trans
        (le_add_of_nonneg_right (sum_nonneg fun _ _ => Real.exp_nonneg _))
  · simp [not_nonempty_iff_eq_empty.mp hn]

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ]

/-- A large-field estimate with conditional density bounded by D
relative to the original law. The moment input concerns one face at
a time under that original law. -/
theorem small_support_tail (S : Finset ι) (hS : S.card ≤ 3)
    (f x : ι → C(X,ℝ)) (k : C(X,ℝ)) (B : Set X) (hB : MeasurableSet B)
    {c r D M : ℝ} (hc : 0 ≤ c) (hD : 0 ≤ D)
    (ht : ∀ u ∈ B, r ≤ ∑ i ∈ S, x i u)
    (hk : ∀ u, k u ≤ D)
    (hm : ∀ i ∈ S, (∫ u, Real.exp (3*(f i u+c*x i u)) ∂μ) ≤ M) :
    (∫ u in B, k u * Real.exp (∑ i ∈ S, f i u) ∂μ) ≤
      D * Real.exp (-c*r) * (1+S.card*M) := by
  let g (i : ι) (u : X) := Real.exp (3*(f i u+c*x i u))
  have hg (i) : Integrable (g i) μ := integrable_continuous_fun μ (by unfold g; fun_prop)
  have he (u) (hu : u ∈ B) :
      k u * Real.exp (∑ i ∈ S, f i u) ≤ D * Real.exp (-c*r) * (1+∑ i ∈ S, g i u) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (sum_charge S hS (fun i => f i u+c*x i u)) (by positivity))
    rw [mul_assoc, ← Real.exp_add, sum_add_distrib, ← mul_sum]
    exact mul_le_mul (hk u) (Real.exp_le_exp.mpr
      (by linarith only [mul_le_mul_of_nonneg_left (ht u hu) hc])) (Real.exp_nonneg _) hD
  have hc' : Continuous (fun u => D * Real.exp (-c*r) * (1+∑ i ∈ S, g i u)) := by
    unfold g
    fun_prop
  have h := integral_mono_ae
    ((integrable_continuous_fun μ
      (show Continuous (fun u => k u * Real.exp (∑ i ∈ S, f i u)) by fun_prop)).integrableOn)
    ((integrable_continuous_fun μ hc').integrableOn)
    ((ae_restrict_iff' hB).mpr (Filter.Eventually.of_forall he))
  refine h.trans ((setIntegral_le_integral (integrable_continuous_fun μ hc')
    (Filter.Eventually.of_forall fun u => ?_)).trans ?_)
  · unfold g
    positivity
  rw [integral_const_mul, integral_add (integrable_const _) (integrable_finsetSum _ fun i _ => hg i),
    integral_const, probReal_univ, one_smul, integral_finsetSum _ fun i _ => hg i]
  exact mul_le_mul_of_nonneg_left (add_le_add_right
    (by simpa using (sum_le_sum hm)) _) (by positivity)

/-- Cancellation of exactly one copy of the marginal density. -/
theorem three_moment {a P c x H : ℝ} (h : 2*a + 3*c*x ≤ 3*P + H) :
    Real.exp (-a) * Real.exp (3 * (a-P+c*x)) ≤ Real.exp H := by
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith

end SmallSupports

section Chords

/-- Two paths can be correlated. The price includes the covariance
and both possible losses of norm of the mean. -/
theorem pair_variance {r s u v : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1)
    (hs : s ∈ Set.Icc (0:ℝ) 1) (hu : u^2 = 1-r^2) (hv : v^2 = 1-s^2) :
    1-r*s+u*v ≤ 121/100 * (u^2+v^2) := by
  rcases le_total r s with h|h
  · have hh := mul_le_mul_of_nonneg_left h hr.1
    nlinarith only [hu,hh,sq_nonneg (21*u-50*v),sq_nonneg v]
  · have hh := mul_le_mul_of_nonneg_left h hs.1
    nlinarith only [hv,hh,sq_nonneg (21*v-50*u),sq_nonneg u]

/-- Diameter two converts the variance part of a chord estimate
to a linear charge. -/
theorem chord_charge {s a b : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 2)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : s ≤ a+b) :
    s^2/2 ≤ a^2 + 6/5*b := by
  by_cases he : s ≤ a
  · nlinarith [hs.1]
  · have hh := mul_nonneg (sub_nonneg.mpr (le_of_not_ge he))
      (sub_nonneg.mpr hs.2)
    have hl := mul_nonneg (sub_nonneg.mpr (le_of_not_ge he)) (sq_nonneg (a-3/5))
    have hg := mul_nonneg (sub_nonneg.mpr hs.2) (sq_nonneg a)
    nlinarith only [hh,hl,hg,hu,sq_nonneg a,sq_nonneg (s/2-a),
      mul_nonneg hs.1 (sub_nonneg.mpr hs.2)]

theorem face_charge {s t k d : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 2)
    (ht : 0 ≤ t) (hk : 0 ≤ k) (hd : 0 ≤ d)
    (hu : s ≤ (Real.sqrt (2*t)+Real.sqrt (8*k)) + 121/100*d) :
    s^2/2 ≤ 4*t + 16*k + 363/250*d := by
  refine (chord_charge hs (by positivity) (by positivity) hu).trans ?_
  nlinarith only [Real.sq_sqrt (show 0 ≤ 2*t by positivity),
    Real.sq_sqrt (show 0 ≤ 8*k by positivity),
    sq_nonneg (Real.sqrt (2*t) - Real.sqrt (8*k))]

/-- S is the fine action and T the sum of first kernel penalties,
including their coefficient four. D counts each link variance once. -/
theorem global_charge {S T D : ℝ} (hs : 0 ≤ S) (ht : 0 ≤ T)
    (hd : D ≤ 91/50*(2*S)) :
    4*S + 16*(6*T/4) + 363/250*(6*D) ≤ (36-1/4)*(S+T) := by
  linarith

/-- A positive test vector for the matrix of prefix incidences
controls the squared path deviations, including translates that
share a physical plaquette. -/
theorem weighted_variance {ι : Type*} (S : Finset ι) (K : ι → ι → ℝ)
    (v x : ι → ℝ) (hv : ∀ i ∈ S, 0 < v i)
    (hk : ∀ i ∈ S, ∀ j ∈ S, 0 ≤ K i j)
    (hs : ∀ i ∈ S, ∀ j ∈ S, K i j = K j i)
    (hr : ∀ i ∈ S, ∑ j ∈ S, K i j * v j ≤ 91/50*v i) :
    (∑ i ∈ S, ∑ j ∈ S, K i j * (x i*x j)) ≤ 91/50 * ∑ i ∈ S, x i ^ 2 := by
  let f (i j : ι) := K i j * v j * (x i^2 / v i)
  have he : (∑ i ∈ S, ∑ j ∈ S, f i j) ≤ 91/50 * ∑ i ∈ S, x i ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    have h := hv i hi
    unfold f
    rw [← sum_mul]
    refine (mul_le_mul_of_nonneg_right (hr i hi) (by positivity)).trans_eq ?_
    field_simp
  have ha : (∑ i ∈ S, ∑ j ∈ S, K i j * (x i*x j)) ≤
      ∑ i ∈ S, ∑ j ∈ S, (f i j + f j i)/2 := by
    refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
    have hi' := hv i hi
    have hj' := hv j hj
    unfold f
    rw [hs j hj i hi]
    field_simp
    nlinarith only [mul_nonneg (hk i hi j hj) (sq_nonneg (x i*v j-x j*v i))]
  simp only [← sum_div, sum_add_distrib] at ha
  have hd : (∑ i ∈ S, ∑ j ∈ S, f j i) = ∑ i ∈ S, ∑ j ∈ S, f i j := sum_comm
  linarith only [ha,he,hd]

/-- At or below y=1.3 the compact trial is separated from
the one-fortieth limiter, even at full strength. -/
theorem interior_clearance {t y : ℝ}
    (hy : y ∈ Set.Icc (0:ℝ) (13/10))
    (hm : t ≤ 2*y+y^2/3+4*y^3/45+y^4/35+2082/10^5*y^5) :
    trialCost t ≤ quarticFloor y + 249/10000*y := by
  have h0 := hy.1
  have hu := hy.2
  let z := 2*y+y^2/3+4*y^3/45+y^4/35+2082/10^5*y^5
  have hz : z ≤ 4 := by
    unfold z
    calc
      _ ≤ 2*(13/10:ℝ)+(13/10)^2/3+4*(13/10)^3/45+(13/10)^4/35+
          2082/10^5*(13/10)^5 := by gcongr
      _ ≤ 4 := by norm_num
  have hz' : t ≤ z := hm
  have he : trialCost t ≤ 405156/10^6*z - 1276/10^6*z^2 := by
    unfold trialCost
    nlinarith only [sq_nonneg t,mul_le_mul_of_nonneg_right
      (hz'.trans hz) (sq_nonneg t),mul_nonneg (sub_nonneg.mpr hz')
        (show 0 ≤ 8-z-t by linarith),hz']
  have hl : 4*y^2+4*y^3/3+7*y^4/15+164*y^5/945 ≤ z^2 := by
    unfold z
    rw [← sub_nonneg]
    ring_nf
    positivity
  have h2 := mul_le_mul_of_nonneg_right hu h0
  have h3 := mul_le_mul_of_nonneg_right hu (sq_nonneg y)
  have h4 := mul_le_mul_of_nonneg_right hu (show 0 ≤ y^3 by positivity)
  have h5 := mul_le_mul_of_nonneg_right hu (show 0 ≤ y^4 by positivity)
  unfold quarticFloor
  have hq : z = _ := show z = 2*y+y^2/3+4*y^3/45+y^4/35+2082/10^5*y^5 from rfl
  linarith only [he,hl,h2,h3,h4,h5,h0,hq]

end Chords

section Retained

variable {n : ℕ}

/-- The envelope can depend on the face. The change agrees with
the given function wherever the clipping constraints are inactive. -/
def limited (U F : C(ℝ,ℝ)) : C(ℝ,ℝ) :=
  ⟨fun x => min (x/40) (max (-U x) (min (U x) (F x))), by fun_prop⟩

lemma unchanged {U F : C(ℝ,ℝ)} {x : ℝ} (h : |F x| ≤ U x) (he : F x ≤ x/40) :
    limited U F x = F x := by
  obtain ⟨hl,hu⟩ := abs_le.mp h
  simp [limited,min_eq_right hu,max_eq_right hl,min_eq_right he]

lemma limited_bounds {U F : C(ℝ,ℝ)} {x : ℝ} (hu : 0 ≤ U x) (hx : 0 ≤ x) :
    |limited U F x| ≤ U x ∧ limited U F x ≤ x/40 := by
  simp only [limited,ContinuousMap.coe_mk]
  exact ⟨abs_le.mpr ⟨le_min (by linarith) (le_max_left _ _),
    (min_le_right _ _).trans (max_le (by linarith) (min_le_left _ _))⟩, min_le_left _ _⟩

theorem retained_debit {U F : C(ℝ,ℝ)} {x : ℝ} (h : |F x| ≤ U x) (hx : 1 ≤ x) :
    (F - limited U F) x ∈ Set.Icc (0:ℝ) (40 * U x ^ 2) := by
  have hw := (abs_nonneg _).trans h
  obtain ⟨hl,hu⟩ := abs_le.mp h
  change F x - min (x/40) (max (-U x) (min (U x) (F x))) ∈ _
  rw [min_eq_right hu,max_eq_right hl]
  rcases le_total (F x) (x/40) with hp|hp
  · rw [min_eq_right hp,sub_self]
    exact ⟨le_rfl,by positivity⟩
  · rw [min_eq_left hp]
    exact ⟨by linarith, by nlinarith [sq_nonneg (U x - 1/40)]⟩

theorem limited_slope {U F : C(ℝ,ℝ)} {x z : ℝ} (hu : 0 ≤ U x) (hx : 0 ≤ x)
    (hz : z ∈ Set.Icc (0:ℝ) 1) :
    |limited U F x * Real.exp (z * limited U F x)| ≤ U x * Real.exp (x/40) := by
  obtain ⟨hl,hb⟩ := limited_bounds (F := F) hu hx
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul hl (Real.exp_le_exp.mpr
    ((mul_le_mul_of_nonneg_left hb hz.1).trans
      (by simpa using mul_le_mul_of_nonneg_right hz.2 (show 0 ≤ x/40 by positivity))))
    (Real.exp_nonneg _) hu

/-- Ratio for restoring the retained term after a simultaneous
change. Its denominator includes the full changed posterior. -/
def restoration (β z : ℝ) (V : Field n) (F G : Face n → C(ℝ,ℝ)) (S : Finset (Face n)) :=
  expectation volume (posterior β V * multiplier β z F S) (multiplier β z G S)

theorem restore_partition (β z : ℝ) (V : Field n) (F G : Face n → C(ℝ,ℝ))
    (S : Finset (Face n)) :
    partition β z V (F+G) S = partition β z V F S * restoration β z V F G S := by
  have he : multiplier β z (F+G) S = multiplier β z F S * multiplier β z G S := by
    ext U
    simp [multiplier,sum_add_distrib,mul_add,Real.exp_add]
  have hw : ∀ U, 0 < (posterior β V * multiplier β z F S) U :=
    fun U => mul_pos (positive β V U) (Real.exp_pos _)
  have hp := WilsonBlockElimination.partition_pos volume _ hw
  change 0 < ∫ U, posterior β V U * multiplier β z F S U at hp
  unfold partition restoration expectation
  rw [he]
  simp only [ContinuousMap.mul_apply, ← mul_assoc]
  field_simp

theorem connected_restoration (β z : ℝ) (V : Field n) (F G : Face n → C(ℝ,ℝ))
    (S : Finset (Face n)) :
    connected (fun A => -Real.log (partition β z V (F+G) A)) S =
      connected (fun A => -Real.log (partition β z V F A)) S +
      connected (fun A => -Real.log (restoration β z V F G A)) S := by
  unfold connected
  rw [← sum_add_distrib]
  refine sum_congr rfl fun A _ => ?_
  have h := WilsonConnectedResponse.partition_pos β z V (F+G) A
  dsimp only
  rw [restore_partition] at h ⊢
  rw [Real.log_mul (left_ne_zero_of_mul h.ne') (right_ne_zero_of_mul h.ne')]
  ring

end Retained

section Forest

variable {ι : Type*}

/-- Compress a signed array to the equal-label blocks. K can already
include the two test vectors. A quadratic bound for all restrictions
then passes to the partition with the same constant. -/
theorem partition_bound {κ : Type*} (S : Finset ι) (K : ι → ι → ℝ)
    (b : ι → ℝ) (g : ι → κ) [DecidableEq κ]
    (h : ∀ A ⊆ S, (∑ i ∈ A, ∑ j ∈ A, K i j) ≤ ∑ i ∈ A, b i) :
    (∑ i ∈ S, ∑ j ∈ S, if g j = g i then K i j else 0) ≤ ∑ i ∈ S, b i := by
  have hm : ∀ i ∈ S, g i ∈ S.image g := fun i hi => mem_image_of_mem g hi
  rw [← sum_fiberwise_of_maps_to hm, ← sum_fiberwise_of_maps_to hm b]
  refine sum_le_sum fun k _ => le_trans ?_ (h _ (filter_subset (fun i => g i = k) S))
  apply le_of_eq
  refine sum_congr rfl fun i hi => ?_
  rw [(mem_filter.mp hi).2, sum_filter]

/-- Every path-min weakening obeys the same quadratic estimate.
The threshold relations are encoded as a similarity with unit diagonal
and the reversed ultrametric inequality. Both signs of K are allowed. -/
theorem forest_bound (S : Finset ι) (K W : ι → ι → ℝ) (b : ι → ℝ)
    (h : ∀ A ⊆ S, (∑ i ∈ A, ∑ j ∈ A, K i j) ≤ ∑ i ∈ A, b i)
    (hu : ∀ i j, W i j ∈ Set.Icc (0:ℝ) 1) (hd : ∀ i, W i i = 1)
    (hs : ∀ i j, W i j = W j i)
    (hw : ∀ i j k, min (W i j) (W j k) ≤ W i k) :
    (∑ i ∈ S, ∑ j ∈ S, W i j * K i j) ≤ ∑ i ∈ S, b i := by
  let J := Set.Ioc (0:ℝ) 1
  let f (i j : ι) := (Set.Ioc 0 (W i j)).indicator (fun _ => K i j)
  have hi (i j : ι) : IntegrableOn (f i j) J volume :=
    (integrableOn_const (by simp [J,Real.volume_Ioc])).indicator measurableSet_Ioc
  have he (i j : ι) : (∫ t in J, f i j t) = W i j * K i j := by
    have hh : Set.Ioc 0 (W i j) ⊆ J := fun _ hx => ⟨hx.1, hx.2.trans (hu i j).2⟩
    unfold f
    rw [setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_self_of_subset_right hh, setIntegral_const, Real.volume_real_Ioc,
      sub_zero, max_eq_left (hu i j).1, smul_eq_mul]
  have hb (t) (ht : t ∈ J) :
      (∑ i ∈ S, ∑ j ∈ S, f i j t) ≤ ∑ i ∈ S, b i := by
    let g (i : ι) := S.filter fun j => t ≤ W i j
    refine le_trans (le_of_eq ?_) (partition_bound S K b g h)
    refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
    have heq : t ≤ W i j ↔ g j = g i := by
      constructor
      · intro hj'
        have hi' : t ≤ W j i := (hs i j) ▸ hj'
        ext k
        simp only [g, mem_filter]
        exact and_congr_right fun _ => ⟨fun hk => (le_min hj' hk).trans (hw i j k),
          fun hk => (le_min hi' hk).trans (hw j i k)⟩
      · intro he'
        have hh : j ∈ g j := mem_filter.mpr ⟨hj, by rw [hd]; exact ht.2⟩
        exact (mem_filter.mp (show j ∈ g i from he' ▸ hh)).2
    simp [f, Set.indicator,ht.1,heq]
  have hs' i : IntegrableOn (fun t => ∑ j ∈ S, f i j t) J volume :=
    integrable_finsetSum S fun j _ => hi i j
  have ha := setIntegral_mono_on (integrable_finsetSum S fun i _ => hs' i)
    (integrableOn_const (by simp [J,Real.volume_Ioc])) measurableSet_Ioc hb
  rw [integral_finsetSum S fun i _ => hs' i, setIntegral_const] at ha
  have hj : volume.real J = 1 := by simp [J,Real.volume_real_Ioc]
  simp only [hj,one_smul] at ha
  refine le_trans (le_of_eq ?_) ha
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum S fun j _ => hi i j]
  exact sum_congr rfl fun j _ => (he i j).symm

end Forest

section Pricing

/-- The fourth probabilists' Hermite polynomial changes sign.
Keep its signed integral against the quintic, paying a constant
times the unmarked moment for the negative part. -/
theorem signed_fourth (t : ℝ) :
    |t^4-6*t^2+3| ≤ t^4-6*t^2+3 + 12 := by
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (t^2-3)]

theorem heat_value {v r : ℝ} (hv : v ∈ Set.Icc (0:ℝ) (138/100))
    (hr : r ∈ Set.Icc (0:ℝ) (34/100)) : heat v r ≤ 1861 := by
  obtain ⟨hl,hu⟩ := hv
  obtain ⟨h0,h1⟩ := hr
  calc
    _ ≤ heat (138/100) (34/100) := by unfold heat; gcongr
    _ ≤ _ := by norm_num [heat]

variable {ι : Type*}

private lemma fourth_sum (S : Finset ι) (w b : ι → ℝ) {c m : ℝ}
    (hw : ∀ i ∈ S, 0 ≤ w i) (hb : ∀ i ∈ S, |b i| ≤ c)
    (hs : ∑ i ∈ S, w i * b i^2 ≤ m) :
    ∑ i ∈ S, w i * b i^4 ≤ c^2*m := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (sq_nonneg c))
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  have h : b i ^ 2 ≤ c^2 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _) (hb i hi) 2
  have hh := hw i hi
  convert mul_le_mul_of_nonneg_right h (show 0 ≤ w i*b i^2 by positivity) using 1
  ring

/-- Thermal third and fourth derivative row for the full envelope
1/22 + x^5/500000, before adding an exponential weight in the energy. -/
theorem envelope_row (S : Finset ι) (w a b : ι → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (ha : ∀ i ∈ S, |a i| ≤ 16/100)
    (hb : ∀ i ∈ S, |b i| ≤ 17/100)
    (hsa : ∑ i ∈ S, w i * a i^2 ≤ 82/100)
    (hsb : ∑ i ∈ S, w i * b i^2 ≤ (97/100)^2) :
    (∑ i ∈ S, ((32 * (49/10) / 22) * (w i*a i^4) +
      (32 * (16200+12*1861/(115/100)^2)/500000) * (w i*b i^4))) ≤ 21/100 := by
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  linarith only [fourth_sum S w a hw ha hsa, fourth_sum S w b hw hb hsb]

/-- The order prices can take their spatial suprema separately.
The tail starts at the second order, and the ratio is independent
of the number of eligible faces. -/
theorem simultaneous_budget {J m B : ℝ} (hm : 0 ≤ m)
    (hJ : J ≤ 22/100*m) (hb : 0 ≤ B) (hB : B*m ≤ 3/200)
    (C : ℕ → ℝ) (N : ℕ)
    (hc : ∀ i ∈ range N, C (i+2) ≤ B*m^2*(1/2)^i) :
    let O := J + ∑ i ∈ range N, C (i+2)
    O ≤ m/4 ∧ O ≤ 139/512*m := by
  have hh : ∑ i ∈ range N, C (i+2) ≤ 3/100*m := by
    refine le_trans (sum_le_sum hc) ?_
    rw [← mul_sum]
    have hu : ∑ i ∈ range N, (1/2:ℝ)^i ≤ 2 := by
      linarith only [geom_sum_mul_neg (1/2:ℝ) N, pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) N]
    exact (mul_le_mul_of_nonneg_left hu (by positivity)).trans
      (by linarith only [mul_le_mul_of_nonneg_right hB hm])
  dsimp only
  constructor <;> linarith

/-- A positive excess at one nonzero fixed angle defeats the
single-marginal exponential test at every sufficiently high order.
Here a and P are divided by the inverse coupling. -/
theorem excess_rate {a P c : ℝ} (h : c ≤ a-P) (k : ℕ)
    (hk : a+c ≤ k*c) : c ≤ (k:ℝ)*(a-P)-a := by
  linarith only [hk, mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) k)]

end Pricing

end Mettapedia.QuantumTheory.YangMills.WilsonBulkResponse
