import Mettapedia.ProbabilityTheory.GibbsBoundaryComparison
import Mettapedia.QuantumTheory.YangMills.SU2WilsonOutgoingInfluence
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedFiniteEnergy

/-!
# Boundary comparison for strongly observed SU(2) links

A one-link linear field gives a normalized Haar conditional. Its angular and
radial sensitivity are small at large field, uniformly in the direction.
With a row bound on the variation of the staple sums this gives a spatial
estimate on any finite set of free links, including after fixing other links.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
noncomputable section

open Finset MeasureTheory
open scoped Quaternion InnerProductSpace Topology

namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonPinnedBand

open Mettapedia.ProbabilityTheory.GibbsBoundaryComparison
open SU2WilsonBlockPilot SU2WilsonCoordinates SU2WilsonAveragedKernel
open SU2WilsonOutgoingInfluence WilsonPinnedIntegral
open SU2WilsonAveragedFiniteEnergy (pin_compl_singleton coordinateMark integral_coordinateMark)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Chordal distance inherited from unit quaternions. -/
def chord : Cost SU2 where
  value u v := ‖quaternion u - quaternion v‖
  self u := by simp
  continuous _ := by fun_prop

lemma chord_le (u v : SU2) : chord.value u v ≤ 2 := by
  apply (norm_sub_le _ _).trans
  norm_num [norm_quaternion]

private lemma compact_integrable {E : Type*} [TopologicalSpace E] [CompactSpace E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsFiniteMeasure μ]
    {f : E → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace _)

/-- Haar probability tilted by the indicated quaternion field. -/
def site (q : ℍ) : Measure SU2 := volume.tilted (fun v => pairing v q)

instance site_probability (q : ℍ) : IsProbabilityMeasure (site q) :=
  isProbabilityMeasure_tilted (compact_integrable (by unfold pairing; fun_prop))

theorem site_integral (q : ℍ) (f : SU2 → ℝ) :
    (∫ v, f v ∂site q) = ∫ v : SU2, f v * rho 1 q v := by
  simp only [site, integral_tilted, smul_eq_mul, rho, Z, weight,
    ContinuousMap.coe_mk, one_mul, mul_comm (Real.exp _ / _) (f _)]

private lemma site_sub {q r : ℍ} {m L : ℝ} (hm : 1664 ≤ m)
    (hq : m ≤ ‖q‖) (hr : m ≤ ‖r‖) (hL : 0 ≤ L)
    (f : SU2 → ℝ) (hf : ∀ u v, |f u - f v| ≤ L * chord.value u v) :
    |(∫ u, f u ∂site q) - ∫ u, f u ∂site r| ≤ 2 * L / m * ‖q-r‖ := by
  have hc : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro x
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero (fun y => dist_nonneg) (fun y => (Real.dist_eq _ _).le.trans (hf y x))
    have hc : Continuous (fun y => L * chord.value y x) := continuous_const.mul (chord.continuous x)
    simpa [chord.self] using hc.tendsto x
  rw [site_integral, site_integral]
  exact linkExpectation_sub_le hm hq hr hL ⟨f,hc⟩ hf

/-- The probability with the full log weight, using product Haar. -/
def joint (W : C(ι → SU2, ℝ)) : Measure (ι → SU2) :=
  (Measure.pi fun _ : ι => (volume : Measure SU2)).tilted W

instance joint_probability (W : C(ι → SU2, ℝ)) : IsProbabilityMeasure (joint W) :=
  isProbabilityMeasure_tilted (compact_integrable (by fun_prop))

/-- The log weight is affine in the quaternion at each single link.
The remaining term may depend on all other links. -/
def Fields (W : C(ι → SU2, ℝ)) (H : ι → (ι → SU2) → ℍ) : Prop :=
  ∀ i x, ∃ c : ℝ, ∀ u, W (Function.update x i u) = c + pairing u (H i x)

private lemma one_average (W : C(ι → SU2, ℝ)) (i : ι) (x : ι → SU2) :
    WilsonPinnedIntegral.average volume ({i}ᶜ : Finset ι) W x =
      ∫ v : SU2, W (Function.update x i v) := by
  let f : C(SU2, ℝ) :=
    ⟨fun v => W (Function.update x i v), W.continuous.comp
      ((continuous_update (A := fun _ : ι => SU2) i).comp
       ((continuous_const (y := x)).prodMk continuous_id))⟩
  rw [average_apply]
  simp_rw [pin_compl_singleton]
  exact integral_coordinateMark volume f i

variable {W V : C(ι → SU2, ℝ)} {H K : ι → (ι → SU2) → ℍ}

/-- Exact stationarity of resampling with the full staple and observation field. -/
theorem Fields.stationary (hw : Fields W H) :
    Stationary (joint W) (fun i x => site (H i x)) := by
  intro i f hf
  let w : C(ι → SU2, ℝ) := ⟨fun x => Real.exp (W x), by fun_prop⟩
  have hpos : ∀ x, 0 < w x := fun x => Real.exp_pos _
  let a := ({i}ᶜ : Finset ι)
  let F : C(ι → SU2, ℝ) := ⟨f,hf⟩
  let p := weightedProject volume w hpos a F
  have he : resample (fun i x => site (H i x)) i f = p := by
    funext x
    obtain ⟨c,hc⟩ := hw i x
    change (∫ v, f (Function.update x i v) ∂site (H i x)) =
      WilsonPinnedIntegral.average volume a (w*F) x / WilsonPinnedIntegral.average volume a w x
    rw [one_average, one_average, site_integral]
    simp only [ContinuousMap.mul_apply, w, F, ContinuousMap.coe_mk, hc, Real.exp_add, mul_assoc,
      rho, Z, weight, one_mul, mul_div_assoc', integral_const_mul, integral_div]
    rw [mul_div_mul_left _ _ (Real.exp_pos c).ne']
    simp_rw [mul_comm (f _) (Real.exp _)]
  rw [he]
  refine ⟨compact_integrable p.continuous, ?_⟩
  have hp : WilsonPinnedIntegral.average volume a (w*p) =
      WilsonPinnedIntegral.average volume a (w*F) := by
    rw [average_mul_of_local volume a w p (weightedProject_local volume w hpos a F)]
    exact average_mul_weightedProject volume w hpos a F
  have hi := congrArg (fun G : C(ι → SU2, ℝ) =>
    ∫ x, G x ∂Measure.pi (fun _ : ι => (volume : Measure SU2))) hp
  rw [WilsonPinnedIntegral.integral_average, WilsonPinnedIntegral.integral_average] at hi
  unfold joint
  rw [integral_tilted, integral_tilted]
  simp only [smul_eq_mul, div_mul_eq_mul_div, integral_div]
  exact congrArg (fun r => r / (∫ x, w x ∂Measure.pi (fun _ : ι => (volume : Measure SU2)))) hi

/-- Comparison from the actual quaternion fields in the two log densities.
A positive depth r means that all nonzero influences from that site reach
sites of depth at least r-1. The exterior changes have depth at most one. -/
theorem fields_comparison [Nonempty ι] (hw : Fields W H) (hv : Fields V K)
    {m : ℝ} (hm : 1664 ≤ m) (hh : ∀ i x, m ≤ ‖H i x‖) (hk : ∀ i x, m ≤ ‖K i x‖)
    (A : ι → ι → ℝ) (b : ι → ℝ) (ha : ∀ i j, 0 ≤ A i j) (hb : ∀ i, 0 ≤ b i)
    (hvar : ∀ i x y, ‖H i x - H i y‖ ≤ ∑ j, A i j * chord.value (x j) (y j))
    (hbd : ∀ i x, ‖H i x - K i x‖ ≤ b i)
    (hrow : ∀ i, b i + 2 * ∑ j, A i j ≤ m/4)
    (r : ι → ℕ) (hnear : ∀ i j, A i j ≠ 0 → r i ≤ r j + 1)
    (hsource : ∀ i, b i ≠ 0 → r i ≤ 1)
    {l : ι → ℝ} {F : (ι → SU2) → ℝ} (hf : Controls chord l F) (hl : ∀ i, 0 ≤ l i) :
    |(∫ x, F x ∂joint W) - ∫ x, F x ∂joint V| ≤ ∑ j, l j * (2 * (1/4:ℝ) ^ r j) := by
  let B (i j : ι) := (2/m) * A i j
  let c (i : ι) := (2/m) * b i
  have hm0 : 0 < m := by linarith
  have hp : Influence chord (fun i x => site (H i x)) B := by
    intro i x y a ha' f hf'
    refine (site_sub hm (hh i x) (hh i y) ha' f hf').trans ?_
    refine (mul_le_mul_of_nonneg_left (hvar i x y) (by positivity : 0 ≤ 2*a/m)).trans_eq ?_
    unfold B
    simp_rw [mul_assoc (2/m), ← mul_sum]
    ring
  have hq : LocalError chord (fun i x => site (H i x)) (fun i x => site (K i x)) c := by
    intro i x a ha' f hf'
    refine (site_sub hm (hh i x) (hk i x) ha' f hf').trans ?_
    refine (mul_le_mul_of_nonneg_left (hbd i x) (by positivity : 0 ≤ 2*a/m)).trans_eq ?_
    unfold c
    ring
  refine layers hp hq hw.stationary hv.stationary (fun i j => mul_nonneg (by positivity) (ha i j))
    (fun i => mul_nonneg (by positivity) (hb i)) (by norm_num) (by norm_num)
    (by norm_num) chord_le ?_ r ?_ ?_ hf hl
  · intro i
    unfold B c
    rw [← mul_sum]
    field_simp
    linarith only [hrow i]
  · intro i j h
    exact hnear i j (fun hz => h (by simp [B,hz]))
  · intro i h
    exact hsource i (fun hz => h (by simp [c,hz]))

section Plaquettes

/-- Order of the four links in the Wilson word, including its two inverses. -/
def face (v : Fin 4 → SU2) : ℝ :=
  (quaternion (v 0) * quaternion (v 1) * star (quaternion (v 2)) * star (quaternion (v 3))).re

/-- The three factors left in the coefficient of a single quaternion. -/
def staple (v : Fin 4 → SU2) (j : Fin 4) : ℍ :=
  let q := fun i => quaternion (v i)
  ![q 3 * q 2 * star (q 1), star (q 0) * q 3 * q 2,
    star (q 3) * q 0 * q 1, q 0 * q 1 * star (q 2)] j

private lemma rotate (a b : ℍ) : (a*b).re = (b*a).re := by
  simp only [Quaternion.re_mul]
  ring

lemma face_eq (v : Fin 4 → SU2) (j : Fin 4) :
    face v = pairing (v j) (staple v j) := by
  rw [pairing_eq_re]
  let q := fun i => quaternion (v i)
  unfold face
  fin_cases j
  · change _ = (q 0 * star (q 3 * q 2 * star (q 1))).re
    simp only [q,star_mul,star_star,mul_assoc]
  · change _ = (q 1 * star (star (q 0) * q 3 * q 2)).re
    simp only [q,star_mul,star_star,mul_assoc]
    rw [rotate (quaternion (v 0)), mul_assoc, mul_assoc]
  · change _ = (q 2 * star (star (q 3) * q 0 * q 1)).re
    rw [← Quaternion.re_star (q 2 * _), star_mul, star_star, rotate _ (star (quaternion (v 3)))]
    simp only [q,mul_assoc]
  · change _ = (q 3 * star (q 0 * q 1 * star (q 2))).re
    rw [← Quaternion.re_star (q 3 * _), star_mul, star_star]

lemma staple_norm (v : Fin 4 → SU2) (j : Fin 4) : ‖staple v j‖ = 1 := by
  fin_cases j <;> simp [staple,norm_mul,norm_quaternion]

lemma staple_congr {v w : Fin 4 → SU2} {j : Fin 4} (h : ∀ i, i ≠ j → v i = w i) :
    staple v j = staple w j := by
  fin_cases j <;> simp [staple] <;> simp_all

private lemma product_sub (a b c d e f : ℍ)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (he : ‖e‖ = 1) (hf : ‖f‖ = 1) :
    ‖a*b*c - d*e*f‖ ≤ ‖a-d‖ + ‖b-e‖ + ‖c-f‖ := by
  rw [show a*b*c - d*e*f = (a-d)*e*f + a*(b-e)*f + a*b*(c-f) by
    simp only [sub_mul,mul_sub]; abel]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans_eq ?_)
  simp [norm_mul,ha,hb,he,hf]

lemma staple_sub (v w : Fin 4 → SU2) (j : Fin 4) :
    ‖staple v j - staple w j‖ ≤
      ∑ i ∈ univ.erase j, chord.value (v i) (w i) := by
  rw [← add_le_add_iff_right (chord.value (v j) (w j)),
    Finset.sum_erase_add _ (fun i => chord.value (v i) (w i)) (mem_univ j), Fin.sum_univ_four]
  fin_cases j <;> simp [staple,chord] <;>
    (first
      | refine (add_le_add (product_sub _ _ _ _ _ _ ?_ ?_ ?_ ?_) le_rfl).trans_eq ?_
      | refine (product_sub _ _ _ _ _ _ ?_ ?_ ?_ ?_).trans_eq ?_) <;>
    simp [norm_quaternion,← star_sub] <;> ring

variable {κ π : Type*} [Fintype π] [DecidableEq κ]

/-- A plaquette list with free and specified links. Locations cannot repeat
in a single plaquette. Spatial and time periods may differ. -/
structure Faces (ι κ π : Type*) where
  loc : π → Fin 4 → ι ⊕ κ
  simple : ∀ p, Function.Injective (loc p)

namespace Faces

variable (L : Faces ι κ π)

def read (z : κ → SU2) (x : ι → SU2) (p : π) (a : Fin 4) :=
  Sum.elim x z (L.loc p a)

omit [Fintype ι] [DecidableEq ι] [Fintype π] [DecidableEq κ] in
lemma read_continuous (z : κ → SU2) (p : π) (a : Fin 4) :
    Continuous (fun x => L.read z x p a) := by
  unfold read
  cases L.loc p a <;> simp only [Sum.elim_inl,Sum.elim_inr] <;> fun_prop

def incident (i : ι) : Finset (π × Fin 4) :=
  univ.filter (fun t => L.loc t.1 t.2 = Sum.inl i)

def localField (β : ℝ) (Y : ι → ℍ) (z : κ → SU2) (i : ι) (x : ι → SU2) :=
  Y i + β • ∑ t ∈ L.incident i, staple (L.read z x t.1) t.2

/-- Full Wilson log weight and the linear observations on free links. -/
def logWeight (β : ℝ) (Y : ι → ℍ) (z : κ → SU2) : C(ι → SU2, ℝ) :=
  ⟨fun x => (∑ i, pairing (x i) (Y i)) - β * ∑ p, (1 - face (L.read z x p)), by
    have hface (p : π) : Continuous (fun x => face (L.read z x p)) := by
      have hc (i : Fin 4) := L.read_continuous z p i
      simp only [face_eq _ 0, staple, Matrix.cons_val_zero, pairing]
      fun_prop
    exact Continuous.sub (continuous_finsetSum Finset.univ fun i _ =>
      (show Continuous (fun x : ι → SU2 => pairing (x i) (Y i)) by unfold pairing; fun_prop))
      (continuous_const.mul (continuous_finsetSum Finset.univ fun p _ => continuous_const.sub (hface p)))⟩

omit [Fintype ι] [Fintype π] in
private lemma face_change (z : κ → SU2) (x : ι → SU2) (i : ι) (u : SU2) (p : π) :
    face (L.read z (Function.update x i u) p) - face (L.read z x p) =
      ∑ a, if L.loc p a = Sum.inl i then
        pairing u (staple (L.read z x p) a) - pairing (x i) (staple (L.read z x p) a) else 0 := by
  have he (j : Fin 4) (hj : L.loc p j ≠ Sum.inl i) :
      L.read z (Function.update x i u) p j = L.read z x p j := by
    unfold read
    cases hw : L.loc p j with
    | inl l =>
      have hl : l ≠ i := fun h => hj (hw.trans (congrArg Sum.inl h))
      simp [hl]
    | inr l => simp
  by_cases ha : ∃ a, L.loc p a = Sum.inl i
  · obtain ⟨a,ha⟩ := ha
    have hh {j : Fin 4} (hj : j ≠ a) : L.loc p j ≠ Sum.inl i :=
      fun h => hj (L.simple p (h.trans ha.symm))
    rw [sum_eq_single a]
    · have hq : staple (L.read z (Function.update x i u) p) a = staple (L.read z x p) a :=
        staple_congr (fun j hj => he j (hh hj))
      rw [face_eq _ a,face_eq _ a,hq]
      simp [read,ha]
    · intro j _ hj
      simp [hh hj]
    · simp
  · push Not at ha
    rw [show L.read z (Function.update x i u) p = L.read z x p from funext fun j => he j (ha j)]
    simp [ha]

theorem fields (β : ℝ) (Y : ι → ℍ) (z : κ → SU2) :
    Fields (L.logWeight β Y z) (L.localField β Y z) := by
  intro i x
  refine ⟨L.logWeight β Y z x - pairing (x i) (L.localField β Y z i x), fun u => ?_⟩
  have h₁ : ∑ j, (pairing (Function.update x i u j) (Y j) - pairing (x j) (Y j)) =
      pairing u (Y i) - pairing (x i) (Y i) := by
    rw [sum_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  rw [sum_sub_distrib] at h₁
  have h₂ : (∑ p, face (L.read z (Function.update x i u) p)) - (∑ p, face (L.read z x p)) =
      ∑ t ∈ L.incident i, (pairing u (staple (L.read z x t.1) t.2) -
                          pairing (x i) (staple (L.read z x t.1) t.2)) := by
    rw [← sum_sub_distrib, incident, sum_filter, ← univ_product_univ, sum_product]
    exact sum_congr rfl fun p _ => L.face_change z x i u p
  rw [sum_sub_distrib] at h₂
  have he (v : SU2) : pairing v (L.localField β Y z i x) =
      pairing v (Y i) + β * ∑ t ∈ L.incident i, pairing v (staple (L.read z x t.1) t.2) := by
    simp [localField,pairing,inner_add_right,real_inner_smul_right,inner_sum]
  rw [he,he]
  simp only [logWeight,ContinuousMap.coe_mk,sum_sub_distrib]
  linarith only [h₁,congrArg (fun t : ℝ => β*t) h₂]

/-- Count a charge on the three other slots of each incident face. -/
def visits (i : ι) (g : ι ⊕ κ → ℝ) :=
  ∑ t ∈ L.incident i, ∑ a ∈ univ.erase t.2, g (L.loc t.1 a)

omit [Fintype ι] in
lemma visits_mono (i : ι) {g h : ι ⊕ κ → ℝ} (hgh : ∀ j, g j ≤ h j) :
    L.visits i g ≤ L.visits i h :=
  sum_le_sum fun _ _ => sum_le_sum fun _ _ => hgh _

omit [Fintype ι] in
lemma visits_const (i : ι) (c : ℝ) : L.visits i (fun _ => c) = (L.incident i).card * (3*c) := by
  simp [visits, Finset.card_erase_of_mem]

omit [Fintype ι] in
lemma visits_nonneg (i : ι) {g : ι ⊕ κ → ℝ} (hg : ∀ j, 0 ≤ g j) : 0 ≤ L.visits i g :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => hg _

def count (i j : ι) := L.visits i (fun a => if a = Sum.inl j then 1 else 0)

def change (z w : κ → SU2) (i : ι) :=
  L.visits i (Sum.elim (fun _ => 0) (fun a => chord.value (z a) (w a)))

lemma visits_free (i : ι) (d : ι → ℝ) :
    L.visits i (Sum.elim d (fun _ => 0)) = ∑ j, L.count i j * d j := by
  have he (a : ι ⊕ κ) :
      Sum.elim d (fun _ => 0) a = ∑ j, (if a = Sum.inl j then 1 else 0) * d j := by
    cases a <;> simp
  unfold count visits
  simp_rw [he]
  conv_lhs =>
    arg 2
    ext t
    rw [sum_comm]
  rw [sum_comm]
  simp_rw [sum_mul]

omit [Fintype ι] in
lemma localField_sub (β : ℝ) (Y : ι → ℍ) (z w : κ → SU2) (i : ι) (x y : ι → SU2) :
    ‖L.localField β Y z i x - L.localField β Y w i y‖ ≤
      |β| * L.visits i (Sum.elim (fun j => chord.value (x j) (y j))
        (fun a => chord.value (z a) (w a))) := by
  rw [localField,localField,add_sub_add_left_eq_sub, ← smul_sub, norm_smul,Real.norm_eq_abs,
    ← sum_sub_distrib]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine (norm_sum_le _ _).trans (sum_le_sum fun t _ => (staple_sub _ _ _).trans_eq ?_)
  apply sum_congr rfl
  intro j _
  unfold read
  cases L.loc t.1 j <;> rfl

lemma total_visits (z w : κ → SU2) (i : ι) :
    L.change z w i + 2 * ∑ j, L.count i j ≤ ((L.incident i).card : ℝ) * 6 := by
  have h := L.visits_free i (fun _ => 2)
  simp only [← sum_mul] at h
  rw [mul_comm (2:ℝ), ← h, change, show (6:ℝ) = 3*2 by norm_num, ← L.visits_const i]
  unfold visits
  rw [← sum_add_distrib]
  refine sum_le_sum fun t _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  cases L.loc t.1 a <;> simp [chord_le]

omit [Fintype ι] in
lemma localField_norm (β : ℝ) (Y : ι → ℍ) (z : κ → SU2) (i : ι) (x : ι → SU2) :
    ‖Y i‖ - |β| * (L.incident i).card ≤ ‖L.localField β Y z i x‖ := by
  let a := ∑ t ∈ L.incident i, staple (L.read z x t.1) t.2
  have ha : ‖a‖ ≤ (L.incident i).card := by
    refine (norm_sum_le _ _).trans ?_
    simp [staple_norm]
  have hb : ‖β • a‖ ≤ |β| * (L.incident i).card := by
    simpa [norm_smul] using mul_le_mul_of_nonneg_left ha (abs_nonneg β)
  change _ ≤ ‖Y i + β • a‖
  linarith only [hb, norm_sub_le (Y i + β • a) (β • a), congrArg norm (add_sub_cancel_right (Y i) (β • a))]

omit [Fintype ι] in
lemma count_nonneg (i j : ι) : 0 ≤ L.count i j :=
  L.visits_nonneg i (fun _ => by split <;> simp)

omit [Fintype ι] in
lemma change_nonneg (z w : κ → SU2) (i : ι) : 0 ≤ L.change z w i :=
  L.visits_nonneg i (fun a => by cases a <;> simp [chord])

lemma localField_inside (β : ℝ) (Y : ι → ℍ) (z : κ → SU2) (i : ι) (x y : ι → SU2) :
    ‖L.localField β Y z i x - L.localField β Y z i y‖ ≤
      ∑ j, (|β| * L.count i j) * chord.value (x j) (y j) := by
  refine (L.localField_sub β Y z z i x y).trans_eq ?_
  simp_rw [chord.self,L.visits_free,mul_assoc,mul_sum]

omit [Fintype ι] in
lemma localField_exterior (β : ℝ) (Y : ι → ℍ) (z w : κ → SU2) (i : ι) (x : ι → SU2) :
    ‖L.localField β Y z i x - L.localField β Y w i x‖ ≤ |β| * L.change z w i := by
  simpa only [chord.self,change] using L.localField_sub β Y z w i x x

/-- At most six incident faces and a sufficiently large field imply
exponential suppression of a boundary change. The rate and threshold
are independent of the number of specified and free links. -/
theorem comparison [Nonempty ι] (β : ℝ) (Y : ι → ℍ) (z w : κ → SU2)
    (hdeg : ∀ i, (L.incident i).card ≤ 6)
    (hpin : ∀ i, max 1664 (144 * |β|) + 6 * |β| ≤ ‖Y i‖)
    (r : ι → ℕ) (hnear : ∀ i j, L.count i j ≠ 0 → r i ≤ r j + 1)
    (hsource : ∀ i, L.change z w i ≠ 0 → r i ≤ 1)
    {l : ι → ℝ} {F : (ι → SU2) → ℝ} (hf : Controls chord l F) (hl : ∀ i, 0 ≤ l i) :
    |(∫ x, F x ∂joint (L.logWeight β Y z)) - ∫ x, F x ∂joint (L.logWeight β Y w)| ≤
        ∑ j, l j * (2 * (1/4:ℝ) ^ r j) := by
  let m := max 1664 (144 * |β|)
  have hd (i : ι) : ((L.incident i).card : ℝ) ≤ 6 := by exact_mod_cast hdeg i
  have hh (a : κ → SU2) (i : ι) (x : ι → SU2) : m ≤ ‖L.localField β Y a i x‖ := by
    refine le_trans ?_ (L.localField_norm β Y a i x)
    unfold m
    linarith only [hpin i,mul_le_mul_of_nonneg_left (hd i) (abs_nonneg β)]
  refine fields_comparison (L.fields β Y z) (L.fields β Y w) (le_max_left _ _)
    (hh z) (hh w) (fun i j => |β| * L.count i j) (fun i => |β| * L.change z w i)
    (fun i j => mul_nonneg (abs_nonneg _) (L.count_nonneg i j))
    (fun i => mul_nonneg (abs_nonneg _) (L.change_nonneg z w i))
    (L.localField_inside β Y z) (L.localField_exterior β Y z w)
    ?_ r ?_ ?_ hf hl
  · intro i
    rw [← mul_sum]
    have h : L.change z w i + 2 * ∑ j, L.count i j ≤ 36 :=
      (L.total_visits z w i).trans (by linarith only [hd i])
    have hm : 144 * |β| ≤ m := le_max_right _ _
    linarith only [hm,mul_le_mul_of_nonneg_left h (abs_nonneg β)]
  · exact fun i j h => hnear i j (right_ne_zero_of_mul h)
  · exact fun i h => hsource i (right_ne_zero_of_mul h)

open WilsonBlockElimination in
private lemma site_oscillation (q z : ℍ) (g : C(SU2, ℝ)) (hg : ∀ x, |g x| ≤ 1/2) :
    |(∫ u, g u ∂site q) - ∫ u, g u ∂site z| ≤ (1/2:ℝ) * ‖q - z‖ := by
  let A := q - z
  let P : C(SU2, ℝ) := ⟨fun v => pairing v A, by unfold pairing; fun_prop⟩
  let W (s : ℝ) := weight 1 (z+s • A)
  let f (s : ℝ) := expectation volume (W s) g
  have hw (s : ℝ) : ∀ x, 0 < W s x := weight_pos _ _
  have hd (t : ℝ) : HasDerivAt f (covariance volume (W t) g P) t := by
    have hc (r : ℝ) (x : SU2) :
        HasDerivAt (fun s : ℝ => W s x) (-(-1) * (W r x * P x)) r := by
      have hh := (((hasDerivAt_id r).mul_const (pairing x A)).const_add (pairing x z)).exp
      simpa only [P,W,weight,ContinuousMap.coe_mk,pairing,inner_add_right,real_inner_smul_right,
        id_eq,neg_neg,one_mul] using hh
    simpa [f] using WilsonBoundaryResponse.hasDerivAt_expectation volume (-1) W
      (fun _ => P) (fun _ => g) (fun _ => 0)
      (by unfold W weight pairing; simp only [ContinuousMap.coe_mk]; fun_prop)
      (by fun_prop) (by fun_prop) (by simp only [ContinuousMap.zero_apply]; exact continuous_const) hc (fun _ _ => hasDerivAt_const _ _) t (hw t)
  have he (t : ℝ) : ‖deriv f t‖ ≤ 1/2 * ‖A‖ := by
    rw [(hd t).deriv,Real.norm_eq_abs]
    have h := (covariance_sq_le volume (W t) g P (hw t)).trans
      (mul_le_mul (covariance_self_le_sq volume _ g (hw t) (by norm_num) hg)
        (covariance_self_le_sq volume _ P (hw t) (norm_nonneg A)
          (fun x => abs_pairing_le x A))
        (covariance_self_nonneg volume _ _ (hw t)) (sq_nonneg _))
    exact le_of_sq_le_sq (by rw [sq_abs,mul_pow]; exact h) (by positivity)
  have hu := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_deriv_le
    (f := f) (fun t _ => (hd t).differentiableAt) (fun t _ => he t)
    (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
  have hs (h : ℍ) : (∫ u, g u ∂site h) = expectation volume (weight 1 h) g := by
    rw [site_integral]
    simp only [rho, Z, ← mul_div_assoc, integral_div, expectation, mul_comm (g _) (weight _ _ _)]
  rw [hs,hs]
  simpa only [f,W,A,Real.norm_eq_abs,zero_smul,add_zero,one_smul,add_sub_cancel,
    add_sub_cancel_left,add_sub_cancel_right, sub_zero,abs_one,mul_one,
    add_sub_assoc,add_comm z q, norm_one] using hu

/-- A central link tested by any continuous mark of modulus at most one half.
This controls total variation by regularity on the compact link space. -/
theorem central_link [Nonempty ι] (β : ℝ) (Y : ι → ℍ) (z w : κ → SU2)
    (hdeg : ∀ i, (L.incident i).card ≤ 6)
    (hpin : ∀ i, max 1664 (144 * |β|) + 6 * |β| ≤ ‖Y i‖)
    (r : ι → ℕ) (hnear : ∀ i j, L.count i j ≠ 0 → r i ≤ r j + 1)
    (hsource : ∀ i, L.change z w i ≠ 0 → r i ≤ 1)
    (i : ι) (hi : 1 < r i) (g : C(SU2, ℝ)) (hg : ∀ x, |g x| ≤ 1/2) :
    |(∫ x, g (x i) ∂joint (L.logWeight β Y z)) -
      ∫ x, g (x i) ∂joint (L.logWeight β Y w)| ≤ 18 * |β| * (1/4:ℝ)^(r i-1) := by
  have eq (a : κ → SU2) :
      (∫ x, g (x i) ∂joint (L.logWeight β Y a)) =
        ∫ x, (∫ u, g u ∂site (L.localField β Y a i x)) ∂joint (L.logWeight β Y a) := by
    have h := ((L.fields β Y a).stationary i (fun x => g (x i))
      (g.continuous.comp (continuous_apply i))).2
    simpa only [resample,Function.update_self] using h.symm
  have he (x : ι → SU2) : L.localField β Y w i x = L.localField β Y z i x := by
    have hz : L.change z w i = 0 := by
      by_contra hn
      exact hi.not_ge (hsource i hn)
    have h := L.localField_exterior β Y z w i x
    rw [hz,mul_zero] at h
    exact (sub_eq_zero.mp (norm_le_zero_iff.mp h)).symm
  rw [eq,eq]
  simp_rw [he]
  have hl (j : ι) : 0 ≤ (1/2:ℝ) * (|β| * L.count i j) :=
    mul_nonneg (by norm_num) (mul_nonneg (abs_nonneg _) (L.count_nonneg _ _))
  refine (L.comparison β Y z w hdeg hpin r hnear hsource ?_ hl).trans ?_
  swap
  · calc
      _ ≤ ∑ j, |β| * L.count i j * (1/4:ℝ)^(r i-1) := by
        refine sum_le_sum fun j _ => ?_
        by_cases hj : L.count i j = 0
        · simp [hj]
        have hdist : (1/4:ℝ)^r j ≤ (1/4:ℝ)^(r i-1) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.sub_le_iff_le_add.mpr (hnear i j hj))
        refine le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hdist
          (mul_nonneg (abs_nonneg _) (L.count_nonneg i j)))
      _ ≤ _ := by
        rw [← sum_mul,← mul_sum, mul_comm (18:ℝ)]
        have hh : ((L.incident i).card : ℝ) ≤ 6 := by exact_mod_cast hdeg i
        have h₀ : (∑ j, L.count i j) ≤ 18 := by
          linarith only [L.total_visits z w i, L.change_nonneg z w i,hh]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₀ (abs_nonneg _))
          (by positivity)
  · intro x y
    refine (site_oscillation _ _ g hg).trans ?_
    have h := mul_le_mul_of_nonneg_left (L.localField_inside β Y z i x y) (by norm_num : (0:ℝ) ≤ 1/2)
    simpa only [mul_sum, mul_assoc] using h

/-- For every event at a single link, the two marginal probabilities
differ by at most the indicated bound. -/
theorem central_event [Nonempty ι] (β : ℝ) (Y : ι → ℍ) (z w : κ → SU2)
    (hdeg : ∀ i, (L.incident i).card ≤ 6)
    (hpin : ∀ i, max 1664 (144 * |β|) + 6 * |β| ≤ ‖Y i‖)
    (r : ι → ℕ) (hnear : ∀ i j, L.count i j ≠ 0 → r i ≤ r j + 1)
    (hsource : ∀ i, L.change z w i ≠ 0 → r i ≤ 1)
    (i : ι) (hi : 1 < r i) {s : Set SU2} (hs : MeasurableSet s) :
    |(joint (L.logWeight β Y z)).real {x | x i ∈ s} -
      (joint (L.logWeight β Y w)).real {x | x i ∈ s}| ≤ 18 * |β| * (1/4:ℝ)^(r i-1) := by
  let μ (a : κ → SU2) := joint (L.logWeight β Y a)
  let f (x : ι → SU2) := x i
  have hf : Measurable f := measurable_pi_apply i
  have (a : κ → SU2) : IsProbabilityMeasure ((μ a).map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  have err (g : C(SU2, ℝ)) (hg : ∀ x, |g x| ≤ 1/2) :
      |(∫ u, g u ∂(μ z).map f) - ∫ u, g u ∂(μ w).map f| ≤ 18 * |β| * (1/4:ℝ)^(r i-1) := by
    rw [integral_map hf.aemeasurable g.continuous.aestronglyMeasurable,
      integral_map hf.aemeasurable g.continuous.aestronglyMeasurable]
    exact L.central_link β Y z w hdeg hpin r hnear hsource i hi g hg
  have h := event_of_continuous ((μ z).map f) ((μ w).map f) err hs
  rw [Measure.real, Measure.real, Measure.map_apply hf hs, Measure.map_apply hf hs] at h
  exact h

end Faces
end Plaquettes
end Mettapedia.QuantumTheory.YangMills.SU2WilsonPinnedBand
