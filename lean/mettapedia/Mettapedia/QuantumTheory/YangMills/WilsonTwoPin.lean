import Mettapedia.QuantumTheory.YangMills.WilsonHolonomyMarginal
import Mathlib.Probability.Moments.Covariance

/-!
# Two plaquettes in a common frame

The frame can be a path product. Choosing two exclusive edges outside
the paths suffices. For the triangular change of variables, only the last
edge has to leave the previously imposed observation unchanged. The faces
can share edges. This construction keeps the two group variables until
after conditioning, so that tests can use their relative orientation.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Real
open scoped Classical Quaternion
namespace Mettapedia.QuantumTheory.YangMills.WilsonTwoPin

open StrongCouplingCrossing (Link Site Plaquette linkAt linkAt_injective holonomy)
open SU2WilsonBlockPilot WilsonDyadicGeometry SU2WilsonAveragedBlock
open WilsonHolonomyMarginal (loop continuous_loop)
open WilsonBlockElimination (partition_pos normalizedLaw integral_normalizedLaw expectation)

variable {n : ℕ}

def shift (l : Link 4 n) (a : SU2) : Field n :=
  fun k => if k = l then a else 1

@[fun_prop] lemma continuous_shift (l : Link 4 n) : Continuous (shift l) := by
  apply continuous_pi
  intro k
  unfold shift
  split_ifs <;> fun_prop

/-- Prefix ending at the starting site of the directed link,
including the inverse letter for a backwards traversal. -/
def linkPrefix (p : Plaquette 4 n) (i : Fin 4) (V : Field n) : SU2 :=
  ![1, V (linkAt p 0), V (linkAt p 0) * V (linkAt p 1) * (V (linkAt p 2))⁻¹,
    loop p V] i

@[fun_prop] lemma continuous_linkPrefix (p : Plaquette 4 n) (i : Fin 4) :
    Continuous (linkPrefix p i) := by
  unfold linkPrefix
  fin_cases i <;> simp <;> fun_prop

def letter (i : Fin 4) (a : SU2) : SU2 := if i.val < 2 then a else a⁻¹

@[fun_prop] lemma continuous_letter (i : Fin 4) : Continuous (letter i) := by
  unfold letter
  split_ifs <;> fun_prop

lemma letter_letter (i : Fin 4) (a : SU2) : letter i (letter i a) = a := by
  unfold letter
  split_ifs <;> simp

lemma loop_shift (p : Plaquette 4 n) (i : Fin 4) (a : SU2) (V : Field n) :
    loop p (shift (linkAt p i) a * V) =
      linkPrefix p i V * letter i a * (linkPrefix p i V)⁻¹ * loop p V := by
  have hi (j k : Fin 4) : linkAt p j = linkAt p k ↔ j = k := (linkAt_injective p).eq_iff
  fin_cases i <;> simp [linkPrefix, loop, holonomy, shift, letter, hi] <;> group

def Avoids (c : C(Field n, SU2)) (l : Link 4 n) : Prop :=
  ∀ (a : SU2) V, c (shift l a * V) = c V

structure Pin (n : ℕ) where
  face : Plaquette 4 n
  side : Fin 4
  frame : C(Field n, SU2)
  stable : Avoids frame (linkAt face side)

namespace Pin

def edge (p : Pin n) := linkAt p.face p.side

def read (p : Pin n) (V : Field n) := p.frame V * loop p.face V * (p.frame V)⁻¹

@[fun_prop] lemma continuous_read (p : Pin n) : Continuous p.read := by
  unfold read
  fun_prop

theorem read_gauge (p : Pin n) (a : Site 4 n → SU2) (b : SU2) (V : Field n)
    (h : p.frame (gaugeAct a V) = b * p.frame V * (a p.face.1)⁻¹) :
    p.read (gaugeAct a V) = b * p.read V * b⁻¹ := by
  have he : loop p.face (gaugeAct a V) = a p.face.1 * loop p.face V * (a p.face.1)⁻¹ :=
    WilsonDyadicGeometry.holonomy_gaugeAct a V p.face
  unfold read
  rw [h, he]
  group

def solve (p : Pin n) (g : SU2) (V : Field n) : Field n :=
  let b := p.frame V * linkPrefix p.face p.side V
  shift p.edge (letter p.side (b⁻¹ * g * ((p.read V)⁻¹ * b))) * V

@[fun_prop] lemma continuous_solve (p : Pin n) :
    Continuous (fun x : SU2 × Field n => p.solve x.1 x.2) := by
  unfold solve
  fun_prop

@[simp] theorem read_solve (p : Pin n) (g : SU2) (V : Field n) : p.read (p.solve g V) = g := by
  unfold solve edge
  dsimp only
  unfold read
  rw [p.stable, loop_shift, letter_letter]
  group

def Clear (p : Pin n) (l : Link 4 n) : Prop :=
  Avoids p.frame l ∧ ∀ j, linkAt p.face j ≠ l

theorem read_other (p q : Pin n) (h : p.Clear q.edge) (g : SU2) (V : Field n) :
    p.read (q.solve g V) = p.read V := by
  unfold solve
  dsimp only
  unfold read
  rw [h.1]
  simp [loop, holonomy, shift, h.2]

private lemma integral_letter (i : Fin 4) (f : SU2 → ℝ) :
    (∫ g, f (letter i g)) = ∫ g, f g := by
  unfold letter
  by_cases h : i.val < 2
  · simp [h]
  · simp only [h, ↓reduceIte]
    exact integral_inv_eq_self _ _

theorem haar (p : Pin n) (f : C(Field n, ℝ)) :
    (∫ g, ∫ V, f (p.solve g V)) = ∫ V, f V := by
  have hi : Continuous (fun x : SU2 × Field n => f (p.solve x.1 x.2)) :=
    f.continuous.comp p.continuous_solve
  have hj : Continuous (fun x : Field n × SU2 => f (shift p.edge x.2 * x.1)) := by fun_prop
  rw [integral_integral_swap (hi.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  calc
    _ = ∫ V, ∫ g, f (shift p.edge g * V) := by
      apply integral_congr_ae
      filter_upwards with V
      let b := p.frame V * linkPrefix p.face p.side V
      let F := fun g => f (shift p.edge (letter p.side g) * V)
      change (∫ g, F (b⁻¹ * g * ((p.read V)⁻¹ * b))) = _
      rw [integral_mul_left_eq_self (fun g => F (g * ((p.read V)⁻¹ * b))) b⁻¹,
        integral_mul_right_eq_self]
      exact integral_letter p.side (fun g => f (shift p.edge g * V))
    _ = ∫ V, f V := by
      rw [integral_integral_swap (hj.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
      simp_rw [integral_mul_left_eq_self (fun V => f V)]
      simp

end Pin

def observation (p q : Pin n) (V : Field n) : SU2 × SU2 := (p.read V, q.read V)

@[fun_prop] lemma continuous_observation (p q : Pin n) : Continuous (observation p q) := by
  unfold observation
  fun_prop

def impose (p q : Pin n) (z : SU2 × SU2) (V : Field n) := p.solve z.1 (q.solve z.2 V)

@[fun_prop] lemma continuous_impose (p q : Pin n) :
    Continuous (fun x : (SU2 × SU2) × Field n => impose p q x.1 x.2) := by
  unfold impose Pin.solve
  fun_prop

theorem observation_impose (p q : Pin n) (h : q.Clear p.edge) (z : SU2 × SU2) (V : Field n) :
    observation p q (impose p q z V) = z := by
  simp [observation, impose, q.read_other p h]

/-- Joint unnormalized Haar density. The edge used for the last change,
that of the first face, must leave the second observation unchanged. -/
def joint (W : C(Field n, ℝ)) (p q : Pin n) : C(SU2 × SU2, ℝ) where
  toFun z := ∫ V, W (impose p q z V)
  continuous_toFun := by
    have hc := continuous_parametric_integral_of_continuous (μ := (volume : Measure (Field n)))
      (f := fun z V => W (impose p q z V)) (W.continuous.comp (continuous_impose p q))
      (s := Set.univ) isCompact_univ
    simpa only [Measure.restrict_univ] using hc

theorem joint_pos (W : C(Field n, ℝ)) (hW : ∀ V, 0 < W V) (p q : Pin n) (z : SU2 × SU2) :
    0 < joint W p q z := by
  have hx : Continuous (fun V : Field n => (z,V)) := continuous_const.prodMk continuous_id
  have hc := (continuous_impose p q).comp hx
  exact partition_pos volume ⟨_, W.continuous.comp hc⟩ (fun V => hW (impose p q z V))

theorem integral_joint (W : C(Field n, ℝ)) (p q : Pin n) :
    (∫ z, joint W p q z) = ∫ V, W V := by
  rw [show (volume : Measure (SU2 × SU2)) = volume.prod volume from rfl,
    integral_prod _ ((joint W p q).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)), ← p.haar W]
  apply integral_congr_ae
  filter_upwards with a
  have hx : Continuous (fun V : Field n => (a,V)) := continuous_const.prodMk continuous_id
  have hc := W.continuous.comp (p.continuous_solve.comp hx)
  exact q.haar ⟨fun V => W (p.solve a V), hc⟩

theorem integral_joint_mul (W : C(Field n, ℝ)) (p q : Pin n) (h : q.Clear p.edge)
    (F : C(SU2 × SU2, ℝ)) :
    (∫ V, W V * F (observation p q V)) = ∫ z, joint W p q z * F z := by
  let f : C(Field n, ℝ) := ⟨fun V => W V * F (observation p q V), by fun_prop⟩
  have he := integral_joint f p q
  simp only [f, joint, ContinuousMap.coe_mk, observation_impose p q h, integral_mul_const] at he
  exact he.symm

/-- Valid for every positive generated weight, including all ancestors
and radial normalizers in the physical Wilson history. -/
theorem law_joint (W : C(Field n, ℝ)) (hW : ∀ V, 0 < W V) (p q : Pin n)
    (h : q.Clear p.edge) :
    (normalizedLaw volume W).map (observation p q) = normalizedLaw volume (joint W p q) := by
  let _ := WilsonBlockElimination.isProbabilityMeasure_normalizedLaw volume _ hW
  let _ := WilsonBlockElimination.isProbabilityMeasure_normalizedLaw volume _ (joint_pos W hW p q)
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro F
  rw [integral_map_of_stronglyMeasurable (continuous_observation p q).measurable
    F.continuous.stronglyMeasurable]
  let f : C(SU2 × SU2, ℝ) := ⟨F, F.continuous⟩
  let k : C(Field n, ℝ) := ⟨fun V => f (observation p q V), by fun_prop⟩
  change (∫ V, k V ∂normalizedLaw volume W) = ∫ z, f z ∂normalizedLaw volume (joint W p q)
  rw [integral_normalizedLaw volume W hW, integral_normalizedLaw volume _ (joint_pos W hW p q),
    expectation, expectation, integral_joint, ← integral_joint_mul _ p q h]
  rfl

theorem law_repeat (μ : Measure (Field n)) (p : Pin n) :
    μ.map (observation p p) = (μ.map p.read).map (fun a => (a, a)) := by
  rw [Measure.map_map (by fun_prop) p.continuous_read.measurable]
  rfl

section Mixture

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

/-- Densities are taken with respect to the same Haar references
before and after mixing. -/
def connected (u v w : ℝ) : ℝ := log (w / (u * v))

/-- The shared-period term uses the product of the two conditional
marginals. The connected term averages a ratio with that product as
weight, before taking its logarithm. -/
theorem connected_mixture (u v w : Ω → ℝ)
    (hu : ∀ x, 0 < u x) (hv : ∀ x, 0 < v x) (hw : ∀ x, 0 < w x)
    (hp : 0 < ∫ x, u x * v x ∂μ) (hz : 0 < ∫ x, w x ∂μ)
    (hm : 0 < (∫ x, u x ∂μ) * (∫ x, v x ∂μ)) :
    connected (∫ x, u x ∂μ) (∫ x, v x ∂μ) (∫ x, w x ∂μ) =
      connected (∫ x, u x ∂μ) (∫ x, v x ∂μ) (∫ x, u x * v x ∂μ) +
      log ((∫ x, u x * v x * Real.exp (connected (u x) (v x) (w x)) ∂μ) /
        ∫ x, u x * v x ∂μ) := by
  have he (x : Ω) : u x * v x * Real.exp (connected (u x) (v x) (w x)) = w x := by
    have ha := mul_pos (hu x) (hv x)
    rw [connected, exp_log (div_pos (hw x) ha), mul_div_cancel₀ _ ha.ne']
  simp_rw [he]
  rw [connected, connected, log_div hz.ne' hm.ne', log_div hp.ne' hm.ne',
    log_div hz.ne' hp.ne']
  ring

theorem connected_difference (u v w : Ω → ℝ)
    (hc : Integrable (fun x => u x * v x) μ) (hw : Integrable w μ) :
    (∫ x, w x ∂μ) - (∫ x, u x ∂μ) * (∫ x, v x ∂μ) =
      (∫ x, w x - u x * v x ∂μ) +
      ((∫ x, u x * v x ∂μ) - (∫ x, u x ∂μ) * (∫ x, v x ∂μ)) := by
  rw [integral_sub hw hc]
  ring

end Mixture

section Regression

open _root_.ProbabilityTheory Finset

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    [Fintype ι] (A : ι → Ω → ℝ)

def predictor (a : ι → ℝ) (x : Ω) : ℝ := ∑ i, a i * A i x

def moments (μ : Measure Ω) : Matrix ι ι ℝ := fun i j => covariance (A i) (A j) μ

omit [IsFiniteMeasure μ] in
lemma mem_predictor (hA : ∀ i, MemLp (A i) 2 μ) (a : ι → ℝ) :
    MemLp (predictor A a) 2 μ :=
  memLp_finsetSum _ (fun i _ => (hA i).const_mul (a i))

lemma predictor_covariance (hA : ∀ i, MemLp (A i) 2 μ) (a : ι → ℝ)
    {G : Ω → ℝ} (hG : MemLp G 2 μ) :
    covariance (predictor A a) G μ = ∑ i, a i * covariance (A i) G μ := by
  unfold predictor
  rw [covariance_fun_sum_left (fun i => (hA i).const_mul (a i)) hG]
  simp_rw [covariance_const_mul_left]

theorem normal_equations (hA : ∀ i, MemLp (A i) 2 μ) (a : ι → ℝ) (i : ι) :
    covariance (A i) (predictor A a) μ = (moments A μ).mulVecLin a i := by
  unfold predictor
  rw [covariance_fun_sum_right (fun j => (hA j).const_mul (a j)) (hA i),
    Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
  exact sum_congr rfl fun j _ => (covariance_const_mul_right (a j)).trans (mul_comm _ _)

/-- Existence and uniqueness in coordinates without a gauge null space.
The covariance matrix uses the same law as the test. -/
theorem fitted (hA : ∀ i, MemLp (A i) 2 μ)
    (hpos : ∀ a, a ≠ 0 → 0 < covariance (predictor A a) (predictor A a) μ)
    (F : Ω → ℝ) :
    ∃! a, ∀ i, covariance (A i) (predictor A a) μ = covariance (A i) F μ := by
  have hi : Function.Injective (moments A μ).mulVecLin := by
    apply LinearMap.ker_eq_bot.mp
    rw [eq_bot_iff]
    intro a ha
    change (moments A μ).mulVecLin a = 0 at ha
    change a = 0
    by_contra hn
    have hc (i : ι) : covariance (A i) (predictor A a) μ = 0 := by
      rw [normal_equations A hA, ha]
      rfl
    have he : covariance (predictor A a) (predictor A a) μ = 0 := by
      rw [predictor_covariance A hA a (mem_predictor A hA a)]
      simp [hc]
    exact (hpos a hn).ne' he
  obtain ⟨a, ha⟩ := LinearMap.injective_iff_surjective.mp hi (fun i => covariance (A i) F μ)
  refine ⟨a, fun i => (normal_equations A hA a i).trans (congrFun ha i), ?_⟩
  intro b hb
  apply hi
  funext i
  exact (normal_equations A hA b i).symm.trans ((hb i).trans (congrFun ha i).symm)

/-- Subtraction of the full linear response leaves the covariance
of the residuals, without independence or Gaussian hypotheses. -/
theorem residual_covariance (hA : ∀ i, MemLp (A i) 2 μ) {F G : Ω → ℝ}
    (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) (a b : ι → ℝ)
    (hf : ∀ i, covariance (A i) (predictor A a) μ = covariance (A i) F μ) :
    covariance (F - predictor A a) (G - predictor A b) μ =
      covariance F G μ - ∑ i, a i * covariance (A i) G μ := by
  have h₁ := mem_predictor A hA a
  have h₂ := mem_predictor A hA b
  have hz (i : ι) : covariance (A i) (F - predictor A a) μ = 0 := by
    rw [covariance_sub_right (hA i) hF h₁, hf i, sub_self]
  have he : covariance (predictor A b) (F - predictor A a) μ = 0 := by
    rw [predictor_covariance A hA b (hF.sub h₁)]
    simp [hz]
  rw [covariance_sub_right (hF.sub h₁) hG h₂, covariance_comm _ (predictor A b),
    he, sub_zero, covariance_sub_left hF h₁ hG,
    predictor_covariance A hA a hG]

/-- Empty selection for the original graph and all nonempty ordered
sets of separating lines for the inverse-covariance subtraction. -/
theorem cut_cancellation {α : Type*} (cuts : Finset α) (weight : ℝ) :
    ∑ S ∈ cuts.powerset, (-1 : ℝ)^S.card * weight =
      if cuts = ∅ then weight else 0 := by
  rw [← sum_mul]
  have he := prod_one_add (f := fun _ : α => (-1:ℝ)) cuts
  simp only [prod_const, add_neg_cancel] at he
  rw [← he]
  by_cases h : cuts = ∅
  · simp [h]
  · simp [h, zero_pow (card_ne_zero.mpr (nonempty_iff_ne_empty.mpr h))]

end Regression

end Mettapedia.QuantumTheory.YangMills.WilsonTwoPin
