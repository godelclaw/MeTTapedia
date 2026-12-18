import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Opposite directions of integration at a boundary

A boundary record is integrated backwards. At fixed record a normalized
kernel draws interior variables forwards. The available comparison may be
restricted to invariant tests. A lower bound on the chance of a good draw
propagates through this comparison, retaining the product of those bounds.

The sets of reachable states need no measurability. Only the local sets
of good draws are measured. In particular there is no need to select
maximizing boundary data or choose an interior state at an intermediate
time.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Finset

namespace Mettapedia.ProbabilityTheory.BoundaryPropagation

variable {X Y Ω : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Ω] {ν : Measure Ω}

/-- An interior update may generate a whole path and keep only its endpoint. -/
structure Draw (X Y : Type*) [MeasurableSpace X] [MeasurableSpace Y]
    {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) where
  weight : X × Ω → ℝ
  out : X × Ω → Y
  density : Measurable weight
  endpoint : Measurable out
  nonneg : ∀ z, 0 ≤ weight z
  one : ∀ x, (∫ u, weight (x,u) ∂ν) = 1

structure Test (R : X → X → Prop) (f : X → ℝ) : Prop where
  measurable : Measurable f
  nonneg : ∀ x, 0 ≤ f x
  le : ∀ x, f x ≤ 1
  invariant : ∀ x y, R x y → f x = f y

namespace Draw

variable (P : Draw X Y ν)

def pull (f : Y → ℝ) (x : X) := ∫ u, P.weight (x,u) * f (P.out (x,u)) ∂ν

def Respects (R : X → X → Prop) (S : Y → Y → Prop) : Prop :=
  ∀ f, Test S f → ∀ x y, R x y → P.pull f x = P.pull f y

/-- Each starting point can use a different measurable set of outputs
of the random draw. No common good noise set is required. -/
def Preserves (U : Set X) (V : Set Y) (p : ℝ) : Prop :=
  ∀ x ∈ U, ∃ D : Set Ω, MeasurableSet D ∧ p ≤ (∫ u in D, P.weight (x,u) ∂ν) ∧
    ∀ u ∈ D, P.out (x,u) ∈ V

/-- A measure-preserving change of frame on the draw space may depend
on the two current states. It suffices to intertwine the two endpoints
up to the outgoing relation. -/
theorem respects_of_map {R : X → X → Prop} {S : Y → Y → Prop}
    (h : ∀ x y, R x y → ∃ T : Ω → Ω, MeasurePreserving T ν ν ∧
        ∀ u, P.weight (y,T u) = P.weight (x,u) ∧ S (P.out (x,u)) (P.out (y,T u))) :
    P.Respects R S := by
  intro f hf x y hr
  obtain ⟨T, hm, he⟩ := h x y hr
  have hh : Measurable (fun u => P.weight (y,u) * f (P.out (y,u))) :=
    (P.density.mul (hf.measurable.comp P.endpoint)).comp
      (measurable_const.prodMk measurable_id)
  have hc := integral_map_of_stronglyMeasurable (μ := ν) hm.measurable hh.stronglyMeasurable
  rw [hm.map_eq] at hc
  change _ = ∫ u, P.weight (y,u)*f (P.out (y,u)) ∂ν
  rw [hc]
  exact integral_congr_ae (ae_of_all _ fun u =>
    congrArg₂ (· * ·) (he u).1.symm (hf.invariant _ _ (he u).2))

theorem integrable (x : X) : Integrable (fun u => P.weight (x,u)) ν := by
  by_contra hn
  have he := P.one x
  rw [integral_undef hn] at he
  exact zero_ne_one he

private lemma pulled {S : Y → Y → Prop} {f : Y → ℝ} (hf : Test S f) (x : X) :
    Integrable (fun u => P.weight (x,u) * f (P.out (x,u))) ν := by
  apply (P.integrable x).mono
  · exact (P.density.mul (hf.measurable.comp P.endpoint) |>.comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  · refine ae_of_all _ fun u => ?_
    dsimp
    rw [abs_mul, abs_of_nonneg (P.nonneg _),
      abs_of_nonneg (hf.nonneg _)]
    exact mul_le_of_le_one_right (P.nonneg _) (hf.le _)

theorem pull_test [SigmaFinite ν] {R : X → X → Prop} {S : Y → Y → Prop}
    (h : P.Respects R S) {f : Y → ℝ} (hf : Test S f) : Test R (P.pull f) := by
  refine ⟨?_, fun x => integral_nonneg (fun _ => mul_nonneg (P.nonneg _) (hf.nonneg _)),
    ?_, h _ hf⟩
  · exact (P.density.mul (hf.measurable.comp P.endpoint)).stronglyMeasurable.integral_prod_right'.measurable
  intro x
  refine le_trans ?_ (P.one x).le
  exact integral_mono (P.pulled hf _) (P.integrable _)
    (fun _ => mul_le_of_le_one_right (P.nonneg _) (hf.le _))

/-- If the test loses at least d on the reachable set, the preceding
test loses at least p d there. -/
theorem pull_le {S : Y → Y → Prop} {U : Set X} {V : Set Y} {p d : ℝ}
    (h : P.Preserves U V p) {f : Y → ℝ} (hf : Test S f) (hd : 0 ≤ d)
    (hv : ∀ y ∈ V, f y ≤ 1-d) {x : X} (hx : x ∈ U) :
    P.pull f x ≤ 1 - p*d := by
  obtain ⟨D,hD,hp,ho⟩ := h x hx
  let g (u : Ω) := P.weight (x,u) - P.weight (x,u)*f (P.out (x,u))
  have hi : Integrable g ν := (P.integrable x).sub (P.pulled hf x)
  have he : p*d ≤ ∫ u, g u ∂ν := by
    refine le_trans ?_ (setIntegral_le_integral (s := D) hi (ae_of_all _ fun u =>
      sub_nonneg.mpr (mul_le_of_le_one_right (P.nonneg _) (hf.le _))))
    refine (mul_le_mul_of_nonneg_right hp hd).trans ?_
    rw [← integral_mul_const]
    refine setIntegral_mono_on ((P.integrable x).mul_const d).integrableOn hi.integrableOn
      hD ?_
    intro u hu
    unfold g
    linarith only [mul_le_mul_of_nonneg_left (hv _ (ho u hu)) (P.nonneg (x,u))]
  unfold g at he
  rw [integral_sub (P.integrable x) (P.pulled hf x), P.one] at he
  unfold pull
  linarith

end Draw

variable {E F : Type*}

/-- Dual estimate for a finite interior measure at each boundary.
The number p is a lower bound for successful propagation at unit
input mass. No lower bound on the actual mass is implied. -/
def Bound (μ : E → Measure X) (R : E → X → X → Prop) (U : E → Set X) (M p : ℝ) :=
  ∀ e f, Test (R e) f → ∀ d ∈ Set.Icc (0:ℝ) 1, (∀ x ∈ U e, f x ≤ 1 - d) →
    (∫ x, f x ∂μ e) ≤ M * (1 - p*d)

private lemma cap {m : Type*} [MeasurableSpace m] {B : Measure m} [IsFiniteMeasure B]
    {f : m → ℝ} (hf : ∀ z, 0 ≤ f z) {L t : ℝ} (hB : B.real Set.univ ≤ L)
    (ht : 0 ≤ t) (h : ∀ z, f z ≤ t) : (∫ z, f z ∂B) ≤ L*t := by
  refine (integral_mono_of_nonneg (ae_of_all _ hf) (integrable_const t)
    (ae_of_all _ h)).trans ?_
  rw [integral_const, smul_eq_mul]
  exact mul_le_mul_of_nonneg_right hB ht

theorem initial {μ : E → Measure X} [∀ e, IsFiniteMeasure (μ e)]
    (R : E → X → X → Prop) {M : ℝ} (hm : ∀ e, (μ e).real Set.univ ≤ M) :
    Bound μ R (fun _ => Set.univ) M 1 := by
  intro e f hf d hd hu
  rw [one_mul]
  exact cap hf.nonneg (hm e) (sub_nonneg.mpr hd.2) (fun x => hu x (Set.mem_univ _))

/-- The exterior data z are chosen with the terminal boundary e fixed.
They specify both the incoming boundary and the normalized forward
draw, independently of the interior variable x. -/
structure Step {A : F → Type*} [∀ e, MeasurableSpace (A e)]
    (μ : E → Measure X) (μ' : F → Measure Y)
    (R : E → X → X → Prop) (R' : F → Y → Y → Prop)
    (U : E → Set X) (V : F → Set Y) (L p : ℝ)
    (B : ∀ e, Measure (A e)) (prev : ∀ e, A e → E)
    (P : ∀ e, A e → Draw X Y ν) : Prop where
  finite : ∀ e, IsFiniteMeasure (B e)
  cost : ∀ e, (B e).real Set.univ ≤ L
  respects : ∀ e z, (P e z).Respects (R (prev e z)) (R' e)
  good : ∀ e z, (P e z).Preserves (U (prev e z)) (V e) p
  compare : ∀ e f, Test (R' e) f →
    (∫ y, f y ∂μ' e) ≤ ∫ z, ∫ x, (P e z).pull f x ∂μ (prev e z) ∂B e

theorem Bound.step [SigmaFinite ν] {A : F → Type*} [∀ e, MeasurableSpace (A e)]
    {μ : E → Measure X} {μ' : F → Measure Y}
    {R : E → X → X → Prop} {R' : F → Y → Y → Prop}
    {U : E → Set X} {V : F → Set Y} {L p M q : ℝ}
    {B : ∀ e, Measure (A e)} {prev : ∀ e, A e → E}
    {P : ∀ e, A e → Draw X Y ν}
    (h : Bound μ R U M q) (hM : 0 ≤ M) (hq : q ∈ Set.Icc (0:ℝ) 1)
    (hp : p ∈ Set.Icc (0:ℝ) 1) (hs : Step μ μ' R R' U V L p B prev P) :
    Bound μ' R' V (M*L) (q*p) := by
  intro e f hf d hd hu
  have := hs.finite e
  have ht (z : A e) := (P e z).pull_test (hs.respects e z) hf
  have hpd : p*d ∈ Set.Icc (0:ℝ) 1 :=
    ⟨mul_nonneg hp.1 hd.1, (mul_le_of_le_one_right hp.1 hd.2).trans hp.2⟩
  have hqpd : q*(p*d) ≤ 1 := (mul_le_of_le_one_right hq.1 hpd.2).trans hq.2
  refine (hs.compare e f hf).trans ?_
  rw [mul_assoc q p, mul_comm M L, mul_assoc]
  refine cap (fun z => integral_nonneg (ht z).nonneg) (hs.cost e)
    (mul_nonneg hM (sub_nonneg.mpr hqpd)) ?_
  intro z
  exact h _ _ (ht z) _ hpd (fun _ hx => (P e z).pull_le (hs.good e z) hf hd.1 hu hx)

theorem Bound.mass {μ : E → Measure X} {R : E → X → X → Prop} {U : E → Set X} {M p : ℝ}
    (h : Bound μ R U M p) (e : E) : (μ e).real Set.univ ≤ M := by
  have ht : Test (R e) (fun _ => (1:ℝ)) :=
    ⟨measurable_const,fun _ => zero_le_one,fun _ => le_rfl,fun _ _ _ => rfl⟩
  simpa using h e _ ht 0 ⟨le_rfl,zero_le_one⟩ (fun _ _ => by simp)

theorem Bound.missed {μ : E → Measure X} {R : E → X → X → Prop} {U : E → Set X} {M p : ℝ}
    (h : Bound μ R U M p) (e : E) {S : Set X} (hs : MeasurableSet S)
    (hr : ∀ x y, R e x y → (x ∈ S ↔ y ∈ S)) (hu : Disjoint (U e) S) :
    (μ e).real S ≤ M*(1-p) := by
  let f : X → ℝ := S.indicator (fun _ => 1)
  have ht : Test (R e) f := by
    refine ⟨measurable_const.indicator hs, Set.indicator_nonneg (fun _ _ => zero_le_one), ?_, ?_⟩
    · intro x
      by_cases hx : x ∈ S <;> simp [f,hx]
    · intro x y he
      by_cases hx : x ∈ S
      · simp [f,hx,(hr x y he).mp hx]
      · simp [f,hx,mt (hr x y he).mpr hx]
  have hh := h e _ ht 1 ⟨zero_le_one, le_rfl⟩ (fun x hx =>
    by simp [f, show x ∉ S from fun hy => Set.disjoint_left.mp hu hx hy])
  simpa [f, integral_indicator hs, setIntegral_const] using hh

section

variable {X E Ω : ℕ → Type*} [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (Ω i)]
    {ν : ∀ i, Measure (Ω i)} [∀ i, SigmaFinite (ν i)]
    {A : ∀ i, E (i+1) → Type*} [∀ i e, MeasurableSpace (A i e)]
    {μ : ∀ i, E i → Measure (X i)} [∀ i e, IsFiniteMeasure (μ i e)]
    {R : ∀ i, E i → X i → X i → Prop} {U : ∀ i, E i → Set (X i)}
    {B : ∀ i e, Measure (A i e)} {prev : ∀ i e, A i e → E i}
    {P : ∀ i e, A i e → Draw (X i) (X (i+1)) (ν i)}

/-- Both state spaces and both integrations may change at each step.
The sets U can encode existence of an entire good history. -/
theorem iterate {L p : ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hi : ∀ e, (μ 0 e).real Set.univ ≤ M) (hu : ∀ e, U 0 e = Set.univ)
    {n : ℕ} (hL : ∀ i < n, 0 ≤ L i) (hp : ∀ i < n, p i ∈ Set.Icc (0:ℝ) 1)
    (hs : ∀ i < n, Step (μ i) (μ (i+1)) (R i) (R (i+1)) (U i) (U (i+1))
      (L i) (p i) (B i) (prev i) (P i)) :
    Bound (μ n) (R n) (U n) (M * ∏ i ∈ range n, L i) (∏ i ∈ range n, p i) := by
  induction n with
  | zero =>
      rw [show U 0 = fun _ => Set.univ from funext hu, range_zero, prod_empty,
        mul_one, prod_empty]
      exact initial _ hi
  | succ n ih =>
      have h := ih (fun i h => hL i (by omega)) (fun i h => hp i (by omega))
        (fun i h => hs i (by omega))
      have ht (i : ℕ) (h : i ∈ range n) := hp i (by have := mem_range.mp h; omega)
      have h₁ : 0 ≤ M * ∏ i ∈ range n, L i :=
        mul_nonneg hM (prod_nonneg fun i h => hL i (by have := mem_range.mp h; omega))
      have h₂ : (∏ i ∈ range n, p i) ∈ Set.Icc (0:ℝ) 1 :=
        ⟨prod_nonneg (fun i h => (ht i h).1), prod_le_one (fun i h => (ht i h).1)
          (fun i h => (ht i h).2)⟩
      rw [prod_range_succ, prod_range_succ, ← mul_assoc]
      exact h.step h₁ h₂ (hp n (by omega)) (hs n (by omega))

end

end Mettapedia.ProbabilityTheory.BoundaryPropagation
