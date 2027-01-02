import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Basic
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
def Profile (μ : E → Measure X) (R : E → X → X → Prop) (U : E → Set X)
    (M : E → ℝ) (p : ℝ) :=
  ∀ e f, Test (R e) f → ∀ d ∈ Set.Icc (0:ℝ) 1, (∀ x ∈ U e, f x ≤ 1 - d) →
    (∫ x, f x ∂μ e) ≤ M e * (1 - p*d)

def Bound (μ : E → Measure X) (R : E → X → X → Prop) (U : E → Set X) (M p : ℝ) :=
  Profile μ R U (fun _ => M) p

theorem Profile.uniform {μ : E → Measure X} {R : E → X → X → Prop} {U : E → Set X}
    {M : E → ℝ} {C p : ℝ} (h : Profile μ R U M p) (hp : p ≤ 1) (hm : ∀ e, M e ≤ C) :
    Bound μ R U C p := by
  intro e f hf d hd hu
  exact (h e f hf d hd hu).trans (mul_le_mul_of_nonneg_right (hm e)
    (sub_nonneg.mpr ((mul_le_of_le_one_left hd.1 hp).trans hd.2)))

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

theorem Profile.step [SigmaFinite ν] {A : F → Type*} [∀ e, MeasurableSpace (A e)]
    {μ : E → Measure X} {μ' : F → Measure Y}
    {R : E → X → X → Prop} {R' : F → Y → Y → Prop}
    {U : E → Set X} {V : F → Set Y} {L p q : ℝ} {M : E → ℝ} {N : F → ℝ}
    {B : ∀ e, Measure (A e)} {prev : ∀ e, A e → E}
    {P : ∀ e, A e → Draw X Y ν}
    (h : Profile μ R U M q) (hq : q ∈ Set.Icc (0:ℝ) 1)
    (hp : p ∈ Set.Icc (0:ℝ) 1) (hs : Step μ μ' R R' U V L p B prev P)
    (hi : ∀ e, Integrable (fun z => M (prev e z)) (B e))
    (hm : ∀ e, (∫ z, M (prev e z) ∂B e) ≤ N e) :
    Profile μ' R' V N (q*p) := by
  intro e f hf d hd hu
  have := hs.finite e
  have ht (z : A e) := (P e z).pull_test (hs.respects e z) hf
  have hpd : p*d ∈ Set.Icc (0:ℝ) 1 :=
    ⟨mul_nonneg hp.1 hd.1, (mul_le_of_le_one_right hp.1 hd.2).trans hp.2⟩
  have hqpd : q*(p*d) ≤ 1 := (mul_le_of_le_one_right hq.1 hpd.2).trans hq.2
  refine (hs.compare e f hf).trans ?_
  rw [mul_assoc q p]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hm e) (sub_nonneg.mpr hqpd))
  rw [← integral_mul_const]
  refine integral_mono_of_nonneg (ae_of_all _ fun z => integral_nonneg (ht z).nonneg)
    ((hi e).mul_const _) (ae_of_all _ fun z => ?_)
  exact h _ _ (ht z) _ hpd (fun _ hx => (P e z).pull_le (hs.good e z) hf hd.1 hu hx)

theorem Bound.step [SigmaFinite ν] {A : F → Type*} [∀ e, MeasurableSpace (A e)]
    {μ : E → Measure X} {μ' : F → Measure Y}
    {R : E → X → X → Prop} {R' : F → Y → Y → Prop}
    {U : E → Set X} {V : F → Set Y} {L p M q : ℝ}
    {B : ∀ e, Measure (A e)} {prev : ∀ e, A e → E}
    {P : ∀ e, A e → Draw X Y ν}
    (h : Bound μ R U M q) (hM : 0 ≤ M) (hq : q ∈ Set.Icc (0:ℝ) 1)
    (hp : p ∈ Set.Icc (0:ℝ) 1) (hs : Step μ μ' R R' U V L p B prev P) :
    Bound μ' R' V (M*L) (q*p) := by
  apply Profile.step h hq hp hs
  · intro e
    have := hs.finite e
    exact integrable_const _
  · intro e
    rw [integral_const, smul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (hs.cost e) hM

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

/-- A cost decaying away from regular data is small there. Near regular
data charge a fixed multiple of the second, more accurate weight. -/
theorem taper {C c K w t u : ℝ} (hC : 1 ≤ C) (hc : 0 < c) (hK : 0 ≤ K) (hw : 0 ≤ w)
    (ht : Real.exp (-K*w) ≤ t) (hu : u ≤ C * Real.exp (-c*w)) :
    u ≤ 1/2 + C * Real.exp (K * (Real.log (2*C) / c)) * t := by
  let r := Real.log (2*C) / c
  have hp : 0 < C := zero_lt_one.trans_le hC
  have hs : 0 < t := (Real.exp_pos _).trans_le ht
  by_cases h : w ≤ r
  · have hm : 1 ≤ Real.exp (K*r) * t := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le)
      rw [← Real.exp_add, Real.one_le_exp_iff]
      linarith only [mul_le_mul_of_nonneg_left h hK]
    have hn : Real.exp (-c*w) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) hw)
    change u ≤ 1/2 + C * Real.exp (K*r) * t
    rw [mul_assoc]
    exact hu.trans ((mul_le_mul_of_nonneg_left (hn.trans hm) hp.le).trans
      (le_add_of_nonneg_left (by norm_num)))
  · have hz := (div_lt_iff₀ hc).mp (lt_of_not_ge h)
    have hn := Real.exp_le_exp.mpr (show -c*w ≤ -Real.log (2*C) by linarith)
    rw [Real.exp_neg, Real.exp_log (by positivity)] at hn
    refine hu.trans ((mul_le_mul_of_nonneg_left hn hp.le).trans ?_)
    rw [show C * (2*C)⁻¹ = 1/2 by field_simp]
    exact le_add_of_nonneg_right (by positivity)

private def price (Q L : ℝ) (i : ℕ) (s : ℝ) :=
  (1/2 : ℝ)^i + 2*Q*(L-(1/2 : ℝ)^i)*s

private lemma half_le (i : ℕ) : (1/2 : ℝ)^i ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

private lemma price_step {m : Type*} [MeasurableSpace m] {B : Measure m} [IsFiniteMeasure B]
    {s : m → ℝ} {M t Q L l : ℝ} (i : ℕ) (hm : 0 ≤ M) (hq : 0 ≤ Q)
    (hL : 1 ≤ L) (hl : 1 ≤ l) (ht : 0 ≤ t) (hs : Integrable s B)
    (ha : B.real Set.univ ≤ 1/2 + Q*t) (hb : (∫ z, s z ∂B) ≤ l*t) :
    (∫ z, M * price Q L i (s z) ∂B) ≤ M * price Q (L*l) (i+1) t := by
  have hw : 0 ≤ 2*Q*(L-(1/2 : ℝ)^i) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr ((half_le i).trans hL))
  unfold price
  rw [integral_const_mul, integral_add (integrable_const _) (hs.const_mul _),
    integral_const, smul_eq_mul, integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ hm
  refine (add_le_add (mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ (1/2 : ℝ)^i))
    (mul_le_mul_of_nonneg_left hb hw)).trans ?_
  rw [pow_succ]
  linarith only [show 0 ≤ (1/2 : ℝ)^i * Q * (l-1) * t from
    mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hl)) ht]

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
        ⟨prod_nonneg (fun i h => (ht i h).1), prod_le_one₀ (fun i h => (ht i h).1)
          (fun i h => (ht i h).2)⟩
      rw [prod_range_succ, prod_range_succ, ← mul_assoc]
      exact h.step h₁ h₂ (hp n (by omega)) (hs n (by omega))

/-- For an exterior comparison with mass at most 1/2 + Q s', suppose
the transported integral of s is at most L s'. The constant 1 + 2Q
is charged once over the entire history. Only the L's accumulate.
The second weights may vanish, and all spaces may change at each step. -/
theorem iterate_tapered {L C p : ℕ → ℝ} {M Q : ℝ} (hM : 0 ≤ M) (hQ : 0 ≤ Q)
    (hi : ∀ e, (μ 0 e).real Set.univ ≤ M) (hu : ∀ e, U 0 e = Set.univ)
    {n : ℕ} (hL : ∀ i < n, 1 ≤ L i) (hp : ∀ i < n, p i ∈ Set.Icc (0:ℝ) 1)
    (hs : ∀ i < n, Step (μ i) (μ (i+1)) (R i) (R (i+1)) (U i) (U (i+1))
      (C i) (p i) (B i) (prev i) (P i))
    (s : ∀ i, E i → ℝ) (hw : ∀ i ≤ n, ∀ e, s i e ∈ Set.Icc (0:ℝ) 1)
    (hsi : ∀ i < n, ∀ e, Integrable (fun z => s i (prev i e z)) (B i e))
    (ha : ∀ i < n, ∀ e, (B i e).real Set.univ ≤ 1/2 + Q * s (i+1) e)
    (hb : ∀ i < n, ∀ e, (∫ z, s i (prev i e z) ∂B i e) ≤ L i * s (i+1) e) :
    Bound (μ n) (R n) (U n) (M * ((1+2*Q) * ∏ i ∈ range n, L i))
      (∏ i ∈ range n, p i) := by
  let D (j : ℕ) := ∏ i ∈ range j, L i
  have hd (j : ℕ) (hj : j ≤ n) : 1 ≤ D j :=
    one_le_prod₀ (fun i h => hL i (lt_of_lt_of_le (mem_range.mp h) hj))
  have ht (j : ℕ) (hj : j ≤ n) : (∏ i ∈ range j, p i) ∈ Set.Icc (0:ℝ) 1 := by
    have hh (i : ℕ) (h : i ∈ range j) := hp i (lt_of_lt_of_le (mem_range.mp h) hj)
    exact ⟨prod_nonneg fun i h => (hh i h).1, prod_le_one₀ (fun i h => (hh i h).1)
      (fun i h => (hh i h).2)⟩
  have run (j : ℕ) (hj : j ≤ n) : Profile (μ j) (R j) (U j)
      (fun e => M * price Q (D j) j (s j e)) (∏ i ∈ range j, p i) := by
    induction j with
    | zero =>
      rw [show U 0 = fun _ => Set.univ from funext hu]
      simpa [D, price, Bound] using initial (R 0) hi
    | succ j ih =>
      have hj' : j < n := hj
      have hh := hs j hj'
      rw [prod_range_succ]
      refine (ih hj'.le).step (ht _ hj'.le) (hp j hj') hh ?_ ?_
      · intro e
        have := hh.finite e
        exact ((integrable_const _).add ((hsi j hj' e).const_mul _)).const_mul _
      · intro e
        have := hh.finite e
        rw [show D (j+1) = D j * L j by unfold D; rw [prod_range_succ]]
        exact price_step j hM hQ (hd j hj'.le) (hL j hj') (hw _ hj e).1
          (hsi _ hj' e) (ha _ hj' e) (hb _ hj' e)
  apply (run n le_rfl).uniform (ht _ le_rfl).2
  intro e
  apply mul_le_mul_of_nonneg_left _ hM
  have hl := hd n le_rfl
  have h₀ := half_le n
  have h₁ := mul_le_of_le_one_right
    (show 0 ≤ 2*Q*(D n-(1/2 : ℝ)^n) from
      mul_nonneg (by positivity) (sub_nonneg.mpr (h₀.trans hl))) (hw _ le_rfl e).2
  change price Q (D n) n (s n e) ≤ (1+2*Q) * D n
  unfold price
  linarith only [h₁, hl, h₀, show 0 ≤ Q*(1/2 : ℝ)^n by positivity]

end

end Mettapedia.ProbabilityTheory.BoundaryPropagation
