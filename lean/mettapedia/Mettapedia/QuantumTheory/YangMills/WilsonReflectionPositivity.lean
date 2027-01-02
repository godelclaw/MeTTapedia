import Mettapedia.QuantumTheory.YangMills.StrongCouplingTwist
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Site reflection positivity of the Wilson density

The reflection planes of an even periodic lattice are sites. Boundary plaquettes
contribute half their action to each closed half. After fixing the variables on
the two planes, the two remaining sets of variables are independent copies, and
the reflection form is an integral of squared absolute values.

`Lattice.wilson_reflection_positive` gives the unnormalized integral statement
at every real coupling. `Lattice.wilson_conditional_square` gives its exact
conditional-square formula under integrability. For bounded measurable
potentials and observables, `Lattice.bounded_wilson_reflection_positive` supplies
integrability and the real, nonnegative reflection form; the partition function
is strictly positive, and the same positivity holds for the Wilson expectation
used in the strong-coupling clustering theorem.
-/

set_option autoImplicit false
noncomputable section

open Finset MeasureTheory
open scoped ComplexConjugate Classical

namespace Mettapedia.QuantumTheory.YangMills.WilsonReflectionPositivity

section ConditionalSquare

variable {B P Ω : Type*} [MeasurableSpace B] [MeasurableSpace P] [MeasurableSpace Ω]
  (ρ : Measure B) (ν : Measure P) [SigmaFinite ρ] [SigmaFinite ν]

/-- The conditional-square identity, with the boundary variables kept outside. -/
theorem integral_conditional_square (g : B → P → ℂ)
    (hi : Integrable (fun x : B × (P × P) => conj (g x.1 x.2.2) * g x.1 x.2.1)
      (ρ.prod (ν.prod ν))) :
    (∫ x : B × (P × P), conj (g x.1 x.2.2) * g x.1 x.2.1 ∂ρ.prod (ν.prod ν)) =
      (↑(∫ b, Complex.normSq (∫ u, g b u ∂ν) ∂ρ : ℝ) : ℂ) := by
  rw [integral_prod _ hi, ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [] with b
  rw [show (fun y : P × P => conj (g b y.2) * g b y.1) =
      (fun y => g b y.1 * conj (g b y.2)) from funext (fun _ => mul_comm _ _),
    integral_prod_mul (g b) (fun u => conj (g b u)), integral_conj, mul_comm]
  exact Complex.normSq_eq_conj_mul_self.symm

/-- Reflection positivity transported from independent halves sharing a boundary.
The integrable case is the conditional-square identity. As usual for the Bochner
integral, a nonintegrable integrand has integral zero. -/
theorem reflection_positive_of_split (μ : Measure Ω)
    (join : B × (P × P) → Ω)
    (hj : MeasurePreserving join (ρ.prod (ν.prod ν)) μ)
    (H : Ω → ℂ) (g : B → P → ℂ)
    (he : ∀ x, H (join x) = conj (g x.1 x.2.2) * g x.1 x.2.1) :
    ∃ r : ℝ, 0 ≤ r ∧ (∫ ω, H ω ∂μ) = (r : ℂ) := by
  by_cases hi : Integrable H μ
  · refine ⟨∫ b, Complex.normSq (∫ u, g b u ∂ν) ∂ρ,
      integral_nonneg (fun _ => Complex.normSq_nonneg _), ?_⟩
    have hc := hj.integrable_comp_of_integrable hi
    have hm := integral_map hj.aemeasurable (hj.map_eq.symm ▸ hi.aestronglyMeasurable)
    rw [hj.map_eq] at hm
    rw [hm]
    simp only [Function.comp_def, he] at hc ⊢
    exact integral_conditional_square ρ ν g hc
  · exact ⟨0, le_rfl, by rw [integral_undef hi]; rfl⟩

end ConditionalSquare

namespace Lattice

open StrongCouplingCrossing

/-- There are `d` spatial directions and one reflected direction. The side is
`2 * (n + 2)`, expressed in the volume indexing of the plaquette expansion. -/
abbrev Site (d n : ℕ) := StrongCouplingCrossing.Site (d + 1) (2 * n + 1)
abbrev Link (d n : ℕ) := StrongCouplingCrossing.Link (d + 1) (2 * n + 1)
abbrev Plaquette (d n : ℕ) := StrongCouplingCrossing.Plaquette (d + 1) (2 * n + 1)

/-- Reflection in the two site planes at first coordinate `0` and `n + 2`. -/
def reflectSite {d n : ℕ} (x : Site d n) : Site d n :=
  fun i => if i = 0 then -x i else x i

@[simp] theorem reflectSite_apply_zero {d n : ℕ} (x : Site d n) :
    reflectSite x 0 = -x 0 := by simp [reflectSite]

@[simp] theorem reflectSite_involutive {d n : ℕ} (x : Site d n) :
    reflectSite (reflectSite x) = x := by
  funext i
  by_cases hi : i = 0 <;> simp [reflectSite, hi]

theorem reflectSite_add {d n : ℕ} (x y : Site d n) :
    reflectSite (x + y) = reflectSite x + reflectSite y := by
  funext i
  by_cases hi : i = 0 <;> simp [reflectSite, hi, add_comm]

theorem reflectSite_sub {d n : ℕ} (x y : Site d n) :
    reflectSite (x - y) = reflectSite x - reflectSite y := by
  funext i
  by_cases hi : i = 0 <;> simp [reflectSite, hi]
  abel

theorem reflectSite_step {d n : ℕ} (μ : Fin (d + 1)) :
    reflectSite (step (n := 2 * n + 1) μ) = if μ = 0 then -step μ else step μ := by
  funext i
  by_cases hμ : μ = 0 <;> by_cases hi : i = 0 <;>
    simp_all [reflectSite, step, Ne.symm]

/-- A temporal link is reflected with reversed orientation. -/
def reflectLink {d n : ℕ} (l : Link d n) : Link d n :=
  (if l.2 = 0 then reflectSite l.1 - step 0 else reflectSite l.1, l.2)

@[simp] theorem reflectLink_direction {d n : ℕ} (l : Link d n) :
    (reflectLink l).2 = l.2 := rfl

@[simp] theorem reflectLink_involutive {d n : ℕ} (l : Link d n) :
    reflectLink (reflectLink l) = l := by
  rcases l with ⟨x, μ⟩
  by_cases hμ : μ = 0
  · simp [reflectLink, hμ, reflectSite_sub, reflectSite_step]
  · simp [reflectLink, hμ]

/-- Positive links excluding the variables on the two reflection planes. -/
def interior {d n : ℕ} (l : Link d n) : Prop :=
  (l.1 0).val < n + 2 ∧ (l.2 = 0 ∨ 0 < (l.1 0).val)

/-- Links on the two fixed planes. These necessarily have spatial direction. -/
def boundary {d n : ℕ} (l : Link d n) : Prop :=
  l.2 ≠ 0 ∧ ((l.1 0).val = 0 ∨ (l.1 0).val = n + 2)

/-- Both ends of a link lie in the closed positive half. -/
def closedHalf {d n : ℕ} (l : Link d n) : Prop :=
  (l.1 0).val ≤ n + 2 ∧ ((l.1 + step (n := 2 * n + 1) l.2) 0).val ≤ n + 2

instance {d n : ℕ} (l : Link d n) : Decidable (interior l) := by
  unfold interior; infer_instance
instance {d n : ℕ} (l : Link d n) : Decidable (boundary l) := by
  unfold boundary; infer_instance
instance {d n : ℕ} (l : Link d n) : Decidable (closedHalf l) := by
  unfold closedHalf; infer_instance

theorem neg_val {n : ℕ} (x : ZMod (2 * n + 1 + 3)) :
    (-x).val = if x.val = 0 then 0 else 2 * n + 4 - x.val := by
  by_cases hx : x = 0
  · simp [hx]
  · have hval : x.val ≠ 0 := (ZMod.val_eq_zero x).not.mpr hx
    simp [ZMod.neg_val, hx, hval, Nat.add_assoc]

theorem neg_sub_one_val {n : ℕ} (x : ZMod (2 * n + 1 + 3)) :
    (-x - 1).val = 2 * n + 3 - x.val := by
  have hx := ZMod.val_lt x
  have he : -x - 1 = -(x + 1) := by ring
  rw [he, neg_val, ZMod.val_add, ZMod.val_one_eq_one_mod]
  rw [Nat.mod_eq_of_lt (show 1 < 2 * n + 1 + 3 by omega)]
  by_cases hh : x.val + 1 < 2 * n + 1 + 3
  · rw [Nat.mod_eq_of_lt hh, ite_eq_right (by omega)]
    omega
  · have hh' : x.val + 1 = 2 * n + 1 + 3 := by omega
    rw [hh', Nat.mod_self, ite_eq_left rfl]
    omega

theorem reflectLink_time {d n : ℕ} (l : Link d n) :
    ((reflectLink l).1 0).val =
      if l.2 = 0 then 2 * n + 3 - (l.1 0).val
      else if (l.1 0).val = 0 then 0 else 2 * n + 4 - (l.1 0).val := by
  by_cases h : l.2 = 0 <;> simp [reflectLink, h, step, neg_val, neg_sub_one_val]

theorem interior_reflect_disjoint {d n : ℕ} {l : Link d n} (h : interior l) :
    ¬ interior (reflectLink l) := by
  have hx := ZMod.val_lt (l.1 0)
  simp only [interior, reflectLink_direction, reflectLink_time] at *
  split_ifs <;> omega

theorem boundary_or_interior {d n : ℕ} (l : Link d n) :
    boundary l ∨ interior l ∨ interior (reflectLink l) := by
  have hx := ZMod.val_lt (l.1 0)
  simp only [boundary, interior, reflectLink_direction, reflectLink_time]
  split_ifs <;> omega

theorem boundary_not_interior {d n : ℕ} {l : Link d n} (h : boundary l) :
    ¬ interior l := by
  rintro ⟨hlt, hμ | hpos⟩
  · exact h.1 hμ
  · rcases h.2 with h | h <;> omega

theorem reflectLink_boundary {d n : ℕ} {l : Link d n} (h : boundary l) :
    reflectLink l = l := by
  apply Prod.ext
  · funext i
    rcases h with ⟨hμ, hx⟩
    simp only [reflectLink, hμ, ↓reduceIte, reflectSite]
    split_ifs with hi
    · subst i
      apply ZMod.val_injective
      rw [neg_val]
      rcases hx with hx | hx <;> rw [hx] <;> split_ifs <;> omega
    · rfl
  · rfl

theorem closedHalf_iff {d n : ℕ} (l : Link d n) :
    closedHalf l ↔ boundary l ∨ interior l := by
  have hx := ZMod.val_lt (l.1 0)
  by_cases hμ : l.2 = 0
  · simp only [closedHalf, boundary, interior, hμ,
      true_or, and_true, Pi.add_apply, step, ↓reduceIte,
      ZMod.val_add, ZMod.val_one_eq_one_mod]
    rw [Nat.mod_eq_of_lt (show 1 < 2 * n + 1 + 3 by omega)]
    by_cases hh : (l.1 0).val + 1 < 2 * n + 1 + 3
    · rw [Nat.mod_eq_of_lt hh]; omega
    · have he : (l.1 0).val + 1 = 2 * n + 1 + 3 := by omega
      rw [he, Nat.mod_self]; omega
  · simp only [closedHalf, boundary, interior, hμ,
      false_or, Pi.add_apply, step, Ne.symm hμ, ↓reduceIte, add_zero, and_self]
    omega

abbrev Boundary (d n : ℕ) := {l : Link d n // boundary l}
abbrev Interior (d n : ℕ) := {l : Link d n // interior l}

def indexJoin {d n : ℕ} : Boundary d n ⊕ (Interior d n ⊕ Interior d n) → Link d n
  | .inl b => b.1
  | .inr (.inl p) => p.1
  | .inr (.inr p) => reflectLink p.1

theorem indexJoin_bijective (d n : ℕ) : Function.Bijective (indexJoin (d := d) (n := n)) := by
  constructor
  · intro x y h
    rcases x with b | p
    · rcases y with c | q
      · exact congrArg Sum.inl (Subtype.ext h)
      · rcases q with q | q
        · change b.1 = q.1 at h
          exact False.elim (boundary_not_interior b.2 (h.symm ▸ q.2))
        · have he : b.1 = q.1 := by
            have := congrArg reflectLink h
            simpa [indexJoin, reflectLink_boundary b.2] using this
          exact False.elim (boundary_not_interior b.2 (he ▸ q.2))
    · rcases p with p | p <;> rcases y with b | q
      · change p.1 = b.1 at h
        exact False.elim (boundary_not_interior b.2 (h ▸ p.2))
      · rcases q with q | q
        · exact congrArg (Sum.inr ∘ Sum.inl) (Subtype.ext h)
        · change p.1 = reflectLink q.1 at h
          exact False.elim (interior_reflect_disjoint q.2 (h ▸ p.2))
      · have he : p.1 = b.1 := by
          have := congrArg reflectLink h
          simpa [indexJoin, reflectLink_boundary b.2] using this
        exact False.elim (boundary_not_interior b.2 (he ▸ p.2))
      · rcases q with q | q
        · change reflectLink p.1 = q.1 at h
          exact False.elim (interior_reflect_disjoint p.2 (h.symm ▸ q.2))
        · apply congrArg (Sum.inr ∘ Sum.inr)
          apply Subtype.ext
          simpa [indexJoin] using congrArg reflectLink h
  · intro l
    rcases boundary_or_interior l with hb | hp | hn
    · exact ⟨.inl ⟨l, hb⟩, rfl⟩
    · exact ⟨.inr (.inl ⟨l, hp⟩), rfl⟩
    · exact ⟨.inr (.inr ⟨reflectLink l, hn⟩), reflectLink_involutive l⟩

def indexEquiv (d n : ℕ) : Boundary d n ⊕ (Interior d n ⊕ Interior d n) ≃ Link d n :=
  Equiv.ofBijective indexJoin (indexJoin_bijective d n)

section Configurations

variable {E : Type*} [Group E] {d n : ℕ}

/-- Site reflection on configurations, including reversal of temporal variables. -/
def theta (ω : Link d n → E) (l : Link d n) : E :=
  if l.2 = 0 then (ω (reflectLink l))⁻¹ else ω (reflectLink l)

@[simp] theorem theta_involutive (ω : Link d n → E) : theta (theta ω) = ω := by
  funext l
  by_cases h : l.2 = 0 <;> simp [theta, h]

/-- Reverse only the negative temporal variables when parametrizing the two halves. -/
def reverseNegative (ω : Link d n → E) (l : Link d n) : E :=
  if l.2 = 0 ∧ interior (reflectLink l) then (ω l)⁻¹ else ω l

variable [MeasurableSpace E] [MeasurableInv E]

theorem measurable_theta : Measurable (theta (E := E) (d := d) (n := n)) := by
  apply measurable_pi_lambda
  intro l
  dsimp [theta]
  split_ifs <;> fun_prop

/-- The product reference law is invariant under site reflection. -/
theorem measurePreserving_theta (ν₀ : Measure E) [IsProbabilityMeasure ν₀]
    (hν : ν₀.map Inv.inv = ν₀) :
    MeasurePreserving (theta (d := d) (n := n))
      (Measure.pi fun _ : Link d n => ν₀) (Measure.pi fun _ : Link d n => ν₀) := by
  let e : Link d n ≃ Link d n :=
    ⟨reflectLink, reflectLink, reflectLink_involutive, reflectLink_involutive⟩
  have hi := measurePreserving_piCongrLeft (fun _ : Link d n => ν₀) e
  have hv : MeasurePreserving (fun (ω : Link d n → E) l => if l.2 = 0 then (ω l)⁻¹ else ω l)
      (Measure.pi fun _ : Link d n => ν₀) (Measure.pi fun _ : Link d n => ν₀) := by
    apply measurePreserving_pi _ _ (f := fun (l : Link d n) (g : E) => if l.2 = 0 then g⁻¹ else g)
    intro l
    split_ifs
    · exact ⟨measurable_inv, hν⟩
    · exact MeasurePreserving.id ν₀
  have he : (⇑(MeasurableEquiv.piCongrLeft (fun _ : Link d n => E) e)) =
      (fun ω l => ω (reflectLink l)) := by
    funext ω l
    have hh := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Link d n => E)
      e ω (reflectLink l)
    simpa only [e, Equiv.coe_fn_mk, reflectLink_involutive] using hh
  rw [he] at hi
  exact hv.comp hi

def sumConfiguration (x : (Boundary d n → E) × ((Interior d n → E) × (Interior d n → E))) :
    Boundary d n ⊕ (Interior d n ⊕ Interior d n) → E :=
  Sum.elim x.1 (Sum.elim x.2.1 x.2.2)

/-- Assemble boundary variables and two independent copies of the positive interior. -/
def join (x : (Boundary d n → E) × ((Interior d n → E) × (Interior d n → E))) :
    Link d n → E :=
  reverseNegative (MeasurableEquiv.piCongrLeft (fun _ : Link d n => E)
    (indexEquiv d n) (sumConfiguration x))

omit [MeasurableInv E] in
theorem join_boundary (x : (Boundary d n → E) × ((Interior d n → E) × (Interior d n → E)))
    (b : Boundary d n) : join x b.1 = x.1 b := by
  have hn : ¬ (b.1.2 = 0 ∧ interior (reflectLink b.1)) := fun h => b.2.1 h.1
  simp only [join, reverseNegative, hn, ↓reduceIte]
  change MeasurableEquiv.piCongrLeft (fun _ : Link d n => E) (indexEquiv d n)
    (sumConfiguration x) (indexEquiv d n (.inl b)) = _
  rw [MeasurableEquiv.piCongrLeft_apply_apply]
  rfl

omit [MeasurableInv E] in
theorem join_interior (x : (Boundary d n → E) × ((Interior d n → E) × (Interior d n → E)))
    (p : Interior d n) : join x p.1 = x.2.1 p := by
  have hn : ¬ (p.1.2 = 0 ∧ interior (reflectLink p.1)) :=
    fun h => interior_reflect_disjoint p.2 h.2
  simp only [join, reverseNegative, hn, ↓reduceIte]
  change MeasurableEquiv.piCongrLeft (fun _ : Link d n => E) (indexEquiv d n)
    (sumConfiguration x) (indexEquiv d n (.inr (.inl p))) = _
  rw [MeasurableEquiv.piCongrLeft_apply_apply]
  rfl

omit [MeasurableInv E] in
theorem join_reflected (x : (Boundary d n → E) × ((Interior d n → E) × (Interior d n → E)))
    (p : Interior d n) : join x (reflectLink p.1) =
      if p.1.2 = 0 then (x.2.2 p)⁻¹ else x.2.2 p := by
  simp only [join, reverseNegative, reflectLink_direction, reflectLink_involutive,
    p.2, and_true]
  have he := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Link d n => E) (indexEquiv d n)
    (sumConfiguration x) (.inr (.inr p))
  change MeasurableEquiv.piCongrLeft (fun _ : Link d n => E) (indexEquiv d n)
    (sumConfiguration x) (reflectLink p.1) = x.2.2 p at he
  rw [he]

theorem measurePreserving_join (ν₀ : Measure E) [IsProbabilityMeasure ν₀]
    (hν : ν₀.map Inv.inv = ν₀) :
    MeasurePreserving (join (d := d) (n := n))
      ((Measure.pi fun _ : Boundary d n => ν₀).prod
        ((Measure.pi fun _ : Interior d n => ν₀).prod (Measure.pi fun _ : Interior d n => ν₀)))
      (Measure.pi fun _ : Link d n => ν₀) := by
  have hrev : MeasurePreserving (reverseNegative (d := d) (n := n))
      (Measure.pi fun _ : Link d n => ν₀) (Measure.pi fun _ : Link d n => ν₀) := by
    apply measurePreserving_pi _ _ (f := fun l g =>
      if l.2 = 0 ∧ interior (reflectLink l) then g⁻¹ else g)
    intro l
    split_ifs
    · exact ⟨measurable_inv, hν⟩
    · exact MeasurePreserving.id ν₀
  have hsum := measurePreserving_sumPiEquivProdPi_symm
    (fun _ : Interior d n ⊕ Interior d n => ν₀)
  have houter := measurePreserving_sumPiEquivProdPi_symm
    (fun _ : Boundary d n ⊕ (Interior d n ⊕ Interior d n) => ν₀)
  have hprod := (MeasurePreserving.id (Measure.pi fun _ : Boundary d n => ν₀)).prod hsum
  exact hrev.comp ((measurePreserving_piCongrLeft (fun _ : Link d n => ν₀)
    (indexEquiv d n)).comp (houter.comp hprod))

/-- Dependence only on links with both endpoints in the closed positive half. -/
def HalfLocal {A : Type*} (F : (Link d n → E) → A) : Prop :=
  ∀ ω ω', (∀ l, closedHalf l → ω l = ω' l) → F ω = F ω'

omit [MeasurableInv E] in
theorem halfLocal_join {A : Type*} {F : (Link d n → E) → A} (hF : HalfLocal F)
    (b : Boundary d n → E) (u v : Interior d n → E) :
    F (join (b, u, v)) = F (join (b, u, u)) := by
  apply hF
  intro l hl
  rcases (closedHalf_iff l).mp hl with hb | hp
  · simpa using (join_boundary (b, u, v) ⟨l, hb⟩).trans
      (join_boundary (b, u, u) ⟨l, hb⟩).symm
  · simpa using (join_interior (b, u, v) ⟨l, hp⟩).trans
      (join_interior (b, u, u) ⟨l, hp⟩).symm

omit [MeasurableInv E] in
theorem halfLocal_theta_join {A : Type*} {F : (Link d n → E) → A} (hF : HalfLocal F)
    (b : Boundary d n → E) (u v : Interior d n → E) :
    F (theta (join (b, u, v))) = F (join (b, v, v)) := by
  apply hF
  intro l hl
  rcases (closedHalf_iff l).mp hl with hb | hp
  · simp only [theta, hb.1, ↓reduceIte, reflectLink_boundary hb]
    exact (join_boundary (b, u, v) ⟨l, hb⟩).trans (join_boundary (b, v, v) ⟨l, hb⟩).symm
  · have h₁ := join_reflected (b, u, v) ⟨l, hp⟩
    have h₂ := join_interior (b, v, v) ⟨l, hp⟩
    dsimp [theta]
    rw [h₁, h₂]
    split_ifs <;> simp

theorem reflection_positive_factorized (ν₀ : Measure E) [IsProbabilityMeasure ν₀]
    (hν : ν₀.map Inv.inv = ν₀) (F : (Link d n → E) → ℂ) (hF : HalfLocal F)
    (W : (Link d n → E) → ℝ) (hW : HalfLocal W) :
    ∃ r : ℝ, 0 ≤ r ∧
      (∫ ω, conj (F (theta ω)) * F ω * (W ω * W (theta ω) : ℝ)
        ∂Measure.pi (fun _ : Link d n => ν₀)) = (r : ℂ) := by
  apply reflection_positive_of_split (Measure.pi fun _ : Boundary d n => ν₀)
    (Measure.pi fun _ : Interior d n => ν₀) _ join (measurePreserving_join ν₀ hν)
    _ (fun b u => F (join (b, u, u)) * (W (join (b, u, u)) : ℂ))
  rintro ⟨b, u, v⟩
  simp only [halfLocal_join hF, halfLocal_theta_join hF,
    halfLocal_join hW, halfLocal_theta_join hW, map_mul, Complex.conj_ofReal]
  push_cast
  ring

end Configurations

/-- Reflection of an unoriented plaquette in its canonical positive orientation. -/
def reflectPlaquette {d n : ℕ} (p : Plaquette d n) : Plaquette d n :=
  ((reflectLink (p.1, p.2.1.1)).1, p.2)

@[simp] theorem reflectPlaquette_plane {d n : ℕ} (p : Plaquette d n) :
    (reflectPlaquette p).2 = p.2 := rfl

@[simp] theorem reflectPlaquette_involutive {d n : ℕ} (p : Plaquette d n) :
    reflectPlaquette (reflectPlaquette p) = p := by
  apply Prod.ext
  · exact congrArg (fun l : Link d n => l.1) (reflectLink_involutive (p.1, p.2.1.1))
  · rfl

def plaquetteEquiv (d n : ℕ) : Plaquette d n ≃ Plaquette d n :=
  ⟨reflectPlaquette, reflectPlaquette, reflectPlaquette_involutive, reflectPlaquette_involutive⟩

theorem plane_second_ne_zero {d : ℕ} (a : StrongCouplingCrossing.Plane (d + 1)) :
    a.1.2 ≠ 0 := by
  intro h
  have := a.2
  rw [h] at this
  exact (not_lt_of_ge (Fin.zero_le _)) this

theorem reflectLink_linkAt_spatial {d n : ℕ} (p : Plaquette d n) (hμ : p.2.1.1 ≠ 0)
    (i : Fin 4) : reflectLink (linkAt p i) = linkAt (reflectPlaquette p) i := by
  have hν := plane_second_ne_zero p.2
  fin_cases i <;>
    simp [linkAt, reflectPlaquette, reflectLink, reflectSite_add, reflectSite_step, hμ, hν]

theorem reflectLink_linkAt_temporal {d n : ℕ} (p : Plaquette d n) (hμ : p.2.1.1 = 0) :
    (reflectLink (linkAt p 0) = linkAt (reflectPlaquette p) 0) ∧
    (reflectLink (linkAt p 1) = linkAt (reflectPlaquette p) 3) ∧
    (reflectLink (linkAt p 2) = linkAt (reflectPlaquette p) 2) ∧
    (reflectLink (linkAt p 3) = linkAt (reflectPlaquette p) 1) := by
  have hν := plane_second_ne_zero p.2
  simp [linkAt, reflectPlaquette, reflectLink, reflectSite_add, reflectSite_step, hμ, hν]
  abel_nf
  trivial

section Action

open StrongCouplingTwist (holonomy)

variable {E : Type*} [Group E] {d n : ℕ}

def plaquetteValue (ψ : E → ℝ) (p : Plaquette d n) (ω : Link d n → E) : ℝ :=
  ψ (holonomy (fun i => ω (linkAt p i)))

/-- A class function even under inversion assigns the same action to a reflected
plaquette, including the temporal plaquettes whose boundary orientation reverses. -/
theorem plaquetteValue_theta (ψ : E → ℝ)
    (hclass : ∀ g h, ψ (g * h * g⁻¹) = ψ h) (hinv : ∀ g, ψ g⁻¹ = ψ g)
    (p : Plaquette d n) (ω : Link d n → E) :
    plaquetteValue ψ p (theta ω) = plaquetteValue ψ (reflectPlaquette p) ω := by
  have hν := plane_second_ne_zero p.2
  by_cases hμ : p.2.1.1 = 0
  · rcases reflectLink_linkAt_temporal p hμ with ⟨h₀, h₁, h₂, h₃⟩
    have he : holonomy (fun i => theta ω (linkAt p i)) =
        (ω (linkAt (reflectPlaquette p) 0))⁻¹ *
          (holonomy (fun i => ω (linkAt (reflectPlaquette p) i)))⁻¹ *
          ((ω (linkAt (reflectPlaquette p) 0))⁻¹)⁻¹ := by
      simp only [holonomy, theta]
      simp only [show (linkAt p 0).2 = p.2.1.1 from rfl,
        show (linkAt p 1).2 = p.2.1.2 from rfl,
        show (linkAt p 2).2 = p.2.1.1 from rfl,
        show (linkAt p 3).2 = p.2.1.2 from rfl, hμ, hν, ↓reduceIte,
        h₀, h₁, h₂, h₃]
      group
    exact (congrArg ψ he).trans ((hclass _ _).trans (hinv _))
  · unfold plaquetteValue
    congr 1
    unfold holonomy
    simp only [theta, show (linkAt p 0).2 = p.2.1.1 from rfl,
      show (linkAt p 1).2 = p.2.1.2 from rfl,
      show (linkAt p 2).2 = p.2.1.1 from rfl,
      show (linkAt p 3).2 = p.2.1.2 from rfl, hμ, hν, ↓reduceIte,
      reflectLink_linkAt_spatial p hμ]

/-- Coefficient of a plaquette in the positive half-action. Fixed-plane
plaquettes have coefficient one half. -/
def halfCoefficient (p : Plaquette d n) : ℝ :=
  if p.2.1.1 = 0 then
    if (p.1 0).val < n + 2 then 1 else 0
  else if (p.1 0).val = 0 ∨ (p.1 0).val = n + 2 then 1 / 2
  else if (p.1 0).val < n + 2 then 1 else 0

theorem halfCoefficient_reflect (p : Plaquette d n) :
    halfCoefficient p + halfCoefficient (reflectPlaquette p) = 1 := by
  have hx := ZMod.val_lt (p.1 0)
  have ht := reflectLink_time (p.1, p.2.1.1)
  change (((reflectPlaquette p).1 0).val) = _ at ht
  simp only [halfCoefficient, reflectPlaquette_plane, ht]
  split_ifs <;> norm_num <;> omega

theorem halfCoefficient_nonneg (p : Plaquette d n) : 0 ≤ halfCoefficient p := by
  unfold halfCoefficient
  split_ifs <;> norm_num

theorem halfCoefficient_le_one (p : Plaquette d n) : halfCoefficient p ≤ 1 := by
  unfold halfCoefficient
  split_ifs <;> norm_num

theorem closedHalf_temporal (x : Site d n) :
    closedHalf (x, 0) ↔ (x 0).val < n + 2 := by
  simp [closedHalf_iff, boundary, interior]

theorem closedHalf_spatial (x : Site d n) (μ : Fin (d + 1)) (hμ : μ ≠ 0) :
    closedHalf (x, μ) ↔ (x 0).val ≤ n + 2 := by
  rw [closedHalf_iff]
  simp only [boundary, interior, hμ, false_or]
  omega

theorem val_add_one_of_lt_half (x : ZMod (2 * n + 1 + 3)) (hx : x.val < n + 2) :
    (x + 1).val = x.val + 1 := by
  rw [ZMod.val_add, ZMod.val_one_eq_one_mod,
    Nat.mod_eq_of_lt (show 1 < 2 * n + 1 + 3 by omega), Nat.mod_eq_of_lt (by omega)]

/-- Every plaquette with nonzero positive-half weight uses only closed-half links. -/
theorem halfCoefficient_local (p : Plaquette d n) (hc : halfCoefficient p ≠ 0)
    (i : Fin 4) : closedHalf (linkAt p i) := by
  have hν := plane_second_ne_zero p.2
  by_cases hμ : p.2.1.1 = 0
  · have hx : (p.1 0).val < n + 2 := by
      by_contra hx
      simp [halfCoefficient, hμ, hx] at hc
    fin_cases i
    · simpa [linkAt, hμ, closedHalf_temporal] using hx
    · change closedHalf (p.1 + step (n := 2 * n + 1) p.2.1.1, p.2.1.2)
      rw [closedHalf_spatial _ _ hν]
      simpa [hμ, step, val_add_one_of_lt_half _ hx] using Nat.succ_le_of_lt hx
    · change closedHalf (p.1 + step (n := 2 * n + 1) p.2.1.2, p.2.1.1)
      rw [hμ, closedHalf_temporal]
      simpa [step, Ne.symm hν] using hx
    · change closedHalf (p.1, p.2.1.2)
      rw [closedHalf_spatial _ _ hν]
      omega
  · have hx : (p.1 0).val ≤ n + 2 := by
      by_contra hx
      have ha : ¬ ((p.1 0).val = 0 ∨ (p.1 0).val = n + 2) := by omega
      have hb : ¬ (p.1 0).val < n + 2 := by omega
      simp only [halfCoefficient, hμ, ha, hb, ↓reduceIte, ne_eq, not_true_eq_false] at hc
    fin_cases i <;>
      simpa [linkAt, closedHalf_spatial, hμ, hν, step, Ne.symm hμ, Ne.symm hν] using hx

def halfAction (ψ : E → ℝ) (ω : Link d n → E) : ℝ :=
  ∑ p : Plaquette d n, halfCoefficient p * plaquetteValue ψ p ω

def halfWeight (ψ : E → ℝ) (β : ℝ) (ω : Link d n → E) : ℝ :=
  Real.exp (-β * halfAction ψ ω)

/-- The real Wilson density on the even torus. -/
def density (ψ : E → ℝ) (β : ℝ) (ω : Link d n → E) : ℝ :=
  ∏ p : Plaquette d n, Real.exp (-β * plaquetteValue ψ p ω)

theorem halfAction_local (ψ : E → ℝ) : HalfLocal (halfAction (d := d) (n := n) ψ) := by
  intro ω ω' h
  apply sum_congr rfl
  intro p _
  by_cases hc : halfCoefficient p = 0
  · simp [hc]
  · congr 1
    apply congrArg ψ
    apply congrArg holonomy
    funext i
    exact h _ (halfCoefficient_local p hc i)

theorem halfWeight_local (ψ : E → ℝ) (β : ℝ) :
    HalfLocal (halfWeight (d := d) (n := n) ψ β) := by
  intro ω ω' h
  simp only [halfWeight, halfAction_local ψ ω ω' h]

theorem halfAction_add_reflection (ψ : E → ℝ)
    (hclass : ∀ g h, ψ (g * h * g⁻¹) = ψ h) (hinv : ∀ g, ψ g⁻¹ = ψ g)
    (ω : Link d n → E) :
    halfAction ψ ω + halfAction ψ (theta ω) = ∑ p : Plaquette d n, plaquetteValue ψ p ω := by
  have he := (plaquetteEquiv d n).sum_comp
    (fun p => halfCoefficient p * plaquetteValue ψ p (theta ω))
  simp only [plaquetteEquiv, Equiv.coe_fn_mk, plaquetteValue_theta ψ hclass hinv,
    reflectPlaquette_involutive] at he
  unfold halfAction
  simp only [plaquetteValue_theta ψ hclass hinv]
  rw [← he, ← sum_add_distrib]
  apply sum_congr rfl
  intro p _
  rw [← add_mul, halfCoefficient_reflect, one_mul]

/-- Exact factorization including half of each fixed-plane plaquette action. -/
theorem density_factorization (ψ : E → ℝ) (β : ℝ)
    (hclass : ∀ g h, ψ (g * h * g⁻¹) = ψ h) (hinv : ∀ g, ψ g⁻¹ = ψ g)
    (ω : Link d n → E) : density ψ β ω = halfWeight ψ β ω * halfWeight ψ β (theta ω) := by
  simp only [density, halfWeight, ← Real.exp_sum, ← Real.exp_add, ← mul_add,
    halfAction_add_reflection ψ hclass hinv, mul_sum]

theorem density_eq_wilsonDensity (ψ : E → ℝ) (β : ℝ) (ω : Link d n → E) :
    (density ψ β ω : ℂ) = StrongCouplingCrossing.wilsonDensity (ψ ∘ holonomy) β ω := by
  simp [density, StrongCouplingCrossing.wilsonDensity, StrongCouplingCrossing.potential,
    plaquetteValue]

variable [MeasurableSpace E] [MeasurableInv E]

/-- Site reflection positivity at every real coupling, for the actual Wilson
plaquette product and every observable depending on the closed positive half. -/
theorem wilson_reflection_positive (ν₀ : Measure E) [IsProbabilityMeasure ν₀]
    (hν : ν₀.map Inv.inv = ν₀) (ψ : E → ℝ) (β : ℝ)
    (hclass : ∀ g h, ψ (g * h * g⁻¹) = ψ h) (hinv : ∀ g, ψ g⁻¹ = ψ g)
    (F : (Link d n → E) → ℂ) (hF : HalfLocal F) :
    ∃ r : ℝ, 0 ≤ r ∧
      (∫ ω, conj (F (theta ω)) * F ω * (density ψ β ω : ℂ)
        ∂Measure.pi (fun _ : Link d n => ν₀)) = (r : ℂ) := by
  simp_rw [density_factorization ψ β hclass hinv]
  exact reflection_positive_factorized ν₀ hν F hF _ (halfWeight_local ψ β)

/-- The reflected integral equals a conditional square whenever it is integrable. -/
theorem wilson_conditional_square (ν₀ : Measure E) [IsProbabilityMeasure ν₀]
    (hν : ν₀.map Inv.inv = ν₀) (ψ : E → ℝ) (β : ℝ)
    (hclass : ∀ g h, ψ (g * h * g⁻¹) = ψ h) (hinv : ∀ g, ψ g⁻¹ = ψ g)
    (F : (Link d n → E) → ℂ) (hF : HalfLocal F)
    (hi : Integrable (fun ω => conj (F (theta ω)) * F ω * (density ψ β ω : ℂ))
      (Measure.pi fun _ : Link d n => ν₀)) :
    (∫ ω, conj (F (theta ω)) * F ω * (density ψ β ω : ℂ)
      ∂Measure.pi (fun _ : Link d n => ν₀)) =
      (↑(∫ b : Boundary d n → E, Complex.normSq
        (∫ u : Interior d n → E, F (join (b, u, u)) *
          (halfWeight ψ β (join (b, u, u)) : ℂ) ∂Measure.pi (fun _ => ν₀))
        ∂Measure.pi (fun _ => ν₀) : ℝ) : ℂ) := by
  let H := fun ω => conj (F (theta ω)) * F ω * (density ψ β ω : ℂ)
  let g := fun (b : Boundary d n → E) (u : Interior d n → E) =>
    F (join (b, u, u)) * (halfWeight ψ β (join (b, u, u)) : ℂ)
  have he (x : (Boundary d n → E) × ((Interior d n → E) × (Interior d n → E))) :
      H (join x) = conj (g x.1 x.2.2) * g x.1 x.2.1 := by
    rcases x with ⟨b, u, v⟩
    dsimp [H, g]
    simp only [density_factorization ψ β hclass hinv,
      halfLocal_join hF, halfLocal_theta_join hF,
      halfLocal_join (halfWeight_local ψ β), halfLocal_theta_join (halfWeight_local ψ β),
      map_mul, Complex.conj_ofReal]
    push_cast
    ring
  have hj := measurePreserving_join (d := d) (n := n) ν₀ hν
  have hc := hj.integrable_comp_of_integrable hi
  have hm := integral_map hj.aemeasurable (hj.map_eq.symm ▸ hi.aestronglyMeasurable)
  rw [hj.map_eq] at hm
  change (∫ ω, H ω ∂Measure.pi (fun _ : Link d n => ν₀)) = _
  rw [hm]
  change Integrable (H ∘ join) _ at hc
  change (∫ x, H (join x) ∂_) = _
  simp only [Function.comp_def, he] at hc ⊢
  exact integral_conditional_square _ _ g hc

variable [MeasurableMul₂ E]

theorem measurable_plaquetteValue {ψ : E → ℝ} (hψ : Measurable ψ) (p : Plaquette d n) :
    Measurable (plaquetteValue ψ p) := by
  apply hψ.comp
  unfold holonomy
  fun_prop

theorem measurable_density {ψ : E → ℝ} (hψ : Measurable ψ) (β : ℝ) :
    Measurable (density (d := d) (n := n) ψ β) := by
  unfold density plaquetteValue holonomy
  fun_prop

omit [MeasurableSpace E] [MeasurableInv E] [MeasurableMul₂ E] in
theorem density_pos (ψ : E → ℝ) (β : ℝ) (ω : Link d n → E) :
    0 < density ψ β ω := by
  exact prod_pos (fun _ _ => Real.exp_pos _)

/-- A uniform finite-volume bound for arbitrary real coupling and bounded potential. -/
def densityBound (d n : ℕ) (β C : ℝ) : ℝ :=
  Real.exp (|β| * C) ^ Fintype.card (Plaquette d n)

omit [MeasurableSpace E] [MeasurableInv E] [MeasurableMul₂ E] in
theorem density_le {ψ : E → ℝ} {C : ℝ} (hψ : ∀ g, |ψ g| ≤ C) (β : ℝ)
    (ω : Link d n → E) : density ψ β ω ≤ densityBound d n β C := by
  unfold density densityBound
  rw [← card_univ, ← Finset.prod_const]
  apply prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le)
  intro p _
  apply Real.exp_le_exp.mpr
  calc
    -β * plaquetteValue ψ p ω ≤ |-β * plaquetteValue ψ p ω| := le_abs_self _
    _ = |β| * |plaquetteValue ψ p ω| := by rw [abs_mul, abs_neg]
    _ ≤ |β| * C := mul_le_mul_of_nonneg_left (hψ _) (abs_nonneg β)

theorem integrable_density (ν₀ : Measure E) [IsProbabilityMeasure ν₀]
    {ψ : E → ℝ} (hψ : Measurable ψ) {C : ℝ} (hbound : ∀ g, |ψ g| ≤ C) (β : ℝ) :
    Integrable (density (d := d) (n := n) ψ β) (Measure.pi fun _ : Link d n => ν₀) := by
  apply (integrable_const (densityBound d n β C)).mono' (measurable_density hψ β).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun ω => by
    simpa only [Real.norm_eq_abs, abs_of_pos (density_pos ψ β ω)] using density_le hbound β ω

theorem partition_pos (ν₀ : Measure E) [IsProbabilityMeasure ν₀]
    {ψ : E → ℝ} (hψ : Measurable ψ) {C : ℝ} (hbound : ∀ g, |ψ g| ≤ C) (β : ℝ) :
    0 < ∫ ω, density ψ β ω ∂Measure.pi (fun _ : Link d n => ν₀) := by
  have hi := integrable_density (d := d) (n := n) ν₀ hψ hbound β
  change Integrable (fun ω => density ψ β ω) _ at hi
  simp only [density, ← Real.exp_sum] at hi ⊢
  exact integral_exp_pos hi

/-- Bounded observables and bounded measurable potentials give genuine integrable
reflection forms, for every real value of the coupling. -/
theorem integrable_reflection_form (ν₀ : Measure E) [IsProbabilityMeasure ν₀]
    {ψ : E → ℝ} (hψ : Measurable ψ) {C : ℝ} (hbound : ∀ g, |ψ g| ≤ C) (β : ℝ)
    {F : (Link d n → E) → ℂ} (hF : Measurable F) {M : ℝ} (hFb : ∀ ω, ‖F ω‖ ≤ M) :
    Integrable (fun ω => conj (F (theta ω)) * F ω * (density ψ β ω : ℂ))
      (Measure.pi fun _ : Link d n => ν₀) := by
  have hM : 0 ≤ M := (norm_nonneg (F fun _ => 1)).trans (hFb _)
  have hm : Measurable (fun ω => conj (F (theta ω)) * F ω * (density ψ β ω : ℂ)) := by
    exact ((Complex.continuous_conj.measurable.comp (hF.comp measurable_theta)).mul hF).mul
      (Complex.measurable_ofReal.comp (measurable_density hψ β))
  apply (integrable_const (M * M * densityBound d n β C)).mono' hm.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro ω
  simp only [norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (density_pos ψ β ω)]
  exact mul_le_mul (mul_le_mul (hFb _) (hFb _) (norm_nonneg _) hM)
    (density_le hbound β ω) (density_pos ψ β ω).le (mul_nonneg hM hM)

/-- Reflection positivity of the normalized Wilson expectation. The normalization
is strictly positive under the bounded-potential hypotheses. -/
theorem normalized_reflection_positive (ν₀ : Measure E) [IsProbabilityMeasure ν₀]
    (hν : ν₀.map Inv.inv = ν₀) {ψ : E → ℝ} (hψ : Measurable ψ)
    {C : ℝ} (hbound : ∀ g, |ψ g| ≤ C) (β : ℝ)
    (hclass : ∀ g h, ψ (g * h * g⁻¹) = ψ h) (hinv : ∀ g, ψ g⁻¹ = ψ g)
    (F : (Link d n → E) → ℂ) (hF : HalfLocal F) :
    ∃ r : ℝ, 0 ≤ r ∧
      ((∫ ω, conj (F (theta ω)) * F ω * (density ψ β ω : ℂ)
        ∂Measure.pi (fun _ : Link d n => ν₀)) /
        (↑(∫ ω, density ψ β ω ∂Measure.pi (fun _ : Link d n => ν₀) : ℝ) : ℂ)) = (r : ℂ) := by
  obtain ⟨r, hr, he⟩ := wilson_reflection_positive ν₀ hν ψ β hclass hinv F hF
  refine ⟨r / (∫ ω, density ψ β ω ∂Measure.pi (fun _ : Link d n => ν₀)),
    div_nonneg hr (partition_pos ν₀ hψ hbound β).le, ?_⟩
  rw [he, Complex.ofReal_div]

/-- The normalized positivity statement uses exactly the expectation from the
strong-coupling crossing and clustering construction. -/
theorem wilsonExpectation_reflection_positive (ν₀ : Measure E) [IsProbabilityMeasure ν₀]
    (hν : ν₀.map Inv.inv = ν₀) {ψ : E → ℝ} (hψ : Measurable ψ)
    {C : ℝ} (hbound : ∀ g, |ψ g| ≤ C) (β : ℝ)
    (hclass : ∀ g h, ψ (g * h * g⁻¹) = ψ h) (hinv : ∀ g, ψ g⁻¹ = ψ g)
    (F : (Link d n → E) → ℂ) (hF : HalfLocal F) :
    ∃ r : ℝ, 0 ≤ r ∧ StrongCouplingCrossing.wilsonExpectation ν₀ (ψ ∘ holonomy) β
      (fun ω => conj (F (theta ω)) * F ω) = (r : ℂ) := by
  unfold StrongCouplingCrossing.wilsonExpectation
  simp_rw [← density_eq_wilsonDensity]
  rw [integral_complex_ofReal]
  exact normalized_reflection_positive ν₀ hν hψ hbound β hclass hinv F hF

/-- Reflection positivity for bounded measurable observables, together with
integrability of the reflected integrand. In particular the result does not
rely on assigning zero to a divergent Bochner integral. -/
theorem bounded_wilson_reflection_positive (ν₀ : Measure E) [IsProbabilityMeasure ν₀]
    (hν : ν₀.map Inv.inv = ν₀) {ψ : E → ℝ} (hψ : Measurable ψ)
    {C : ℝ} (hbound : ∀ g, |ψ g| ≤ C) (β : ℝ)
    (hclass : ∀ g h, ψ (g * h * g⁻¹) = ψ h) (hinv : ∀ g, ψ g⁻¹ = ψ g)
    {F : (Link d n → E) → ℂ} (hF : Measurable F) {M : ℝ} (hFb : ∀ ω, ‖F ω‖ ≤ M)
    (hlocal : HalfLocal F) :
    Integrable (fun ω => conj (F (theta ω)) * F ω * (density ψ β ω : ℂ))
      (Measure.pi fun _ : Link d n => ν₀) ∧
    (∫ ω, conj (F (theta ω)) * F ω * (density ψ β ω : ℂ)
      ∂Measure.pi (fun _ : Link d n => ν₀)).im = 0 ∧
    0 ≤ (∫ ω, conj (F (theta ω)) * F ω * (density ψ β ω : ℂ)
      ∂Measure.pi (fun _ : Link d n => ν₀)).re := by
  obtain ⟨r, hr, he⟩ := wilson_reflection_positive ν₀ hν ψ β hclass hinv F hlocal
  exact ⟨integrable_reflection_form ν₀ hψ hbound β hF hFb,
    by rw [he]; rfl, by simpa only [he, Complex.ofReal_re] using hr⟩

end Action

section Pinning

variable {E : Type*} [Group E] {d n : ℕ}

/-- Pin a specified set of links to the identity. -/
def pin (S : Finset (Link d n)) (ω : Link d n → E) (l : Link d n) : E :=
  if l ∈ S then 1 else ω l

theorem pin_theta (S : Finset (Link d n))
    (hS : ∀ l, reflectLink l ∈ S ↔ l ∈ S) (ω : Link d n → E) :
    pin S (theta ω) = theta (pin S ω) := by
  funext l
  by_cases hl : l ∈ S
  · have hr := (hS l).mpr hl
    simp [pin,theta,hl,hr]
  · have hr : reflectLink l ∉ S := by simpa only [hS] using hl
    simp [pin,theta,hl,hr]

theorem HalfLocal.comp_pin {A : Type*} (S : Finset (Link d n))
    {F : (Link d n → E) → A} (hF : HalfLocal F) : HalfLocal (fun ω => F (pin S ω)) := by
  intro ω ω' h
  apply hF
  intro l hl
  by_cases hS : l ∈ S
  · simp [pin,hS]
  · simp only [pin,hS,ite_false]
    exact h l hl

variable [MeasurableSpace E] [MeasurableInv E] [MeasurableMul₂ E]

theorem measurable_pin (S : Finset (Link d n)) : Measurable (pin (E := E) S) := by
  apply measurable_pi_lambda
  intro l
  by_cases h : l ∈ S
  · simpa only [pin,h,ite_true] using (measurable_const : Measurable (fun _ : Link d n → E => (1:E)))
  · simpa only [pin,h,ite_false] using (measurable_pi_apply l : Measurable (fun ω : Link d n → E => ω l))

/-- Reflection-invariant coordinate pinning preserves the conditional-square
factorization. The pinned links are not integrated as Wilson variables. -/
theorem pinned_wilson_reflection_positive (ν₀ : Measure E) [IsProbabilityMeasure ν₀]
    (hν : ν₀.map Inv.inv = ν₀) (S : Finset (Link d n))
    (hS : ∀ l, reflectLink l ∈ S ↔ l ∈ S) (ψ : E → ℝ) (β : ℝ)
    (hclass : ∀ g h, ψ (g*h*g⁻¹)=ψ h) (hinv : ∀ g, ψ g⁻¹=ψ g)
    (F : (Link d n → E) → ℂ) (hF : HalfLocal F) :
    ∃ r : ℝ, 0 ≤ r ∧
      (∫ ω, conj (F (theta (pin S ω))) * F (pin S ω) * (density ψ β (pin S ω) : ℂ)
        ∂Measure.pi (fun _ : Link d n => ν₀)) = (r:ℂ) := by
  have h := reflection_positive_factorized ν₀ hν (fun ω => F (pin S ω)) (hF.comp_pin S)
    (fun ω => halfWeight ψ β (pin S ω)) ((halfWeight_local ψ β).comp_pin S)
  simpa only [pin_theta S hS,← density_factorization ψ β hclass hinv] using h

/-- The pinned reflection form is integrable for bounded measurable data. -/
theorem integrable_pinned_reflection_form (ν₀ : Measure E) [IsProbabilityMeasure ν₀]
    (S : Finset (Link d n)) {ψ : E → ℝ} (hψ : Measurable ψ) {C : ℝ}
    (hbound : ∀ g, |ψ g| ≤ C) (β : ℝ)
    {F : (Link d n → E) → ℂ} (hF : Measurable F) {M : ℝ} (hFb : ∀ ω, ‖F ω‖ ≤ M) :
    Integrable (fun ω => conj (F (theta (pin S ω))) * F (pin S ω) * (density ψ β (pin S ω) : ℂ))
      (Measure.pi fun _ : Link d n => ν₀) := by
  have hM : 0 ≤ M := (norm_nonneg (F fun _ => 1)).trans (hFb _)
  have hm : Measurable (fun ω => conj (F (theta (pin S ω))) * F (pin S ω) * (density ψ β (pin S ω) : ℂ)) := by
    exact ((Complex.continuous_conj.measurable.comp (hF.comp (measurable_theta.comp (measurable_pin S)))).mul
      (hF.comp (measurable_pin S))).mul
      (Complex.measurable_ofReal.comp ((measurable_density hψ β).comp (measurable_pin S)))
  apply (integrable_const (M*M*densityBound d n β C)).mono' hm.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro ω
  simp only [norm_mul,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (density_pos ψ β (pin S ω))]
  exact mul_le_mul (mul_le_mul (hFb _) (hFb _) (norm_nonneg _) hM)
    (density_le hbound β (pin S ω)) (density_pos ψ β (pin S ω)).le (mul_nonneg hM hM)
/-- The even coarse skeleton on an even fine torus. -/
def skeleton (d n : ℕ) : Finset (Link d n) :=
  Finset.univ.filter (fun l => ∀ i : Fin (d+1), i ≠ l.2 → (l.1 i).val % 2=0)

theorem mem_skeleton_reflect (l : Link d n) : reflectLink l ∈ skeleton d n ↔ l ∈ skeleton d n := by
  have he (z : ZMod (2*n+1+3)) : (-z).val % 2=0 ↔ z.val % 2=0 := by
    rw [neg_val]
    split_ifs <;> have hz := z.val_lt <;> omega
  have hf (k : Link d n) (hk : k ∈ skeleton d n) : reflectLink k ∈ skeleton d n := by
    simp only [skeleton,Finset.mem_filter,Finset.mem_univ,true_and] at hk ⊢
    intro i hi
    change i ≠ k.2 at hi
    have hh := hk i hi
    by_cases hμ : k.2=0
    · have hi0 : i ≠ 0 := by simpa only [hμ] using hi
      simpa [reflectLink,hμ,reflectSite,hi0,StrongCouplingCrossing.step,Pi.sub_apply] using hh
    · by_cases hi0 : i=0
      · subst i
        simpa [reflectLink,hμ,reflectSite] using (he (k.1 0)).mpr hh
      · simpa [reflectLink,hμ,reflectSite,hi0] using hh
  exact ⟨fun h => by simpa only [reflectLink_involutive] using hf (reflectLink l) h, hf l⟩


end Pinning

section RealReflection
variable {E : Type*} [Group E] {d n : ℕ}

/-- The real reflection form with a specified set of pinned links. -/
def pinnedForm [MeasurableSpace E] (ν : Measure E) (S : Finset (Link d n))
    (ψ : E → ℝ) (β : ℝ) (F G : (Link d n → E) → ℝ) : ℝ :=
  ∫ U, F (theta (pin S U))*G (pin S U)*density ψ β (pin S U)
    ∂Measure.pi (fun _ : Link d n => ν)

theorem density_theta (ψ : E → ℝ) (β : ℝ)
    (hclass : ∀ g h, ψ (g*h*g⁻¹)=ψ h) (hinv : ∀ g, ψ g⁻¹=ψ g) (U : Link d n → E) :
    density ψ β (theta U) = density ψ β U := by
  rw [density_factorization ψ β hclass hinv,density_factorization ψ β hclass hinv]
  simp only [theta_involutive,mul_comm]

variable [TopologicalSpace E] [IsTopologicalGroup E]

@[fun_prop] theorem continuous_theta : Continuous (theta (E := E) (d := d) (n := n)) := by
  apply continuous_pi
  intro l
  dsimp [theta]
  split_ifs <;> fun_prop

@[fun_prop] theorem continuous_pin (S : Finset (Link d n)) : Continuous (pin (E := E) S) := by
  apply continuous_pi
  intro l
  dsimp [pin]
  split_ifs <;> fun_prop

@[fun_prop] theorem continuous_density {ψ : E → ℝ} (hψ : Continuous ψ) (β : ℝ) :
    Continuous (density (d := d) (n := n) ψ β) := by
  unfold density plaquetteValue StrongCouplingTwist.holonomy
  fun_prop

variable [MeasurableSpace E] [BorelSpace E] [CompactSpace E] [SecondCountableTopology E]
variable (ν : Measure E) [IsProbabilityMeasure ν]

theorem integrable_pinnedForm (S : Finset (Link d n)) {ψ : E → ℝ} (hψ : Continuous ψ) (β : ℝ)
    (F G : C(Link d n → E,ℝ)) :
    Integrable (fun U => F (theta (pin S U))*G (pin S U)*density ψ β (pin S U))
      (Measure.pi fun _ : Link d n => ν) := by
  have hc : Continuous (fun U : Link d n → E =>
      F (theta (pin S U))*G (pin S U)*density ψ β (pin S U)) := by fun_prop
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem pinnedForm_comm (hν : ν.map Inv.inv=ν) (S : Finset (Link d n))
    (hS : ∀ l, reflectLink l∈S ↔ l∈S) {ψ : E → ℝ} (hψ : Continuous ψ) (β : ℝ)
    (hclass : ∀ g h, ψ (g*h*g⁻¹)=ψ h) (hinv : ∀ g, ψ g⁻¹=ψ g)
    (F G : C(Link d n → E,ℝ)) :
    pinnedForm ν S ψ β F G = pinnedForm ν S ψ β G F := by
  have hm := measurePreserving_theta (d := d) (n := n) ν hν
  have hi := integrable_pinnedForm ν S hψ β F G
  have he := integral_map hm.aemeasurable (hm.map_eq.symm ▸ hi.aestronglyMeasurable)
  rw [hm.map_eq] at he
  unfold pinnedForm
  rw [he]
  apply integral_congr_ae
  filter_upwards [] with U
  simp only [pin_theta S hS,theta_involutive,density_theta ψ β hclass hinv]
  ring

theorem pinnedForm_self_nonneg (hν : ν.map Inv.inv=ν) (S : Finset (Link d n))
    (hS : ∀ l, reflectLink l∈S ↔ l∈S) (ψ : E → ℝ) (β : ℝ)
    (hclass : ∀ g h, ψ (g*h*g⁻¹)=ψ h) (hinv : ∀ g, ψ g⁻¹=ψ g)
    (F : (Link d n → E) → ℝ) (hF : HalfLocal F) : 0 ≤ pinnedForm ν S ψ β F F := by
  obtain ⟨r,hr,he⟩ := pinned_wilson_reflection_positive ν hν S hS ψ β hclass hinv
    (fun U => (F U : ℂ)) (fun U V h => congrArg Complex.ofReal (hF U V h))
  simp only [Complex.conj_ofReal,← Complex.ofReal_mul,integral_complex_ofReal] at he
  have hh := Complex.ofReal_injective he
  unfold pinnedForm
  rw [hh]
  exact hr

theorem pinnedForm_add_smul (S : Finset (Link d n)) {ψ : E → ℝ} (hψ : Continuous ψ) (β : ℝ)
    (F G : C(Link d n → E,ℝ)) (t : ℝ) :
    pinnedForm ν S ψ β (t • F+G) (t • F+G) =
      t^2*pinnedForm ν S ψ β F F + t*pinnedForm ν S ψ β F G +
      t*pinnedForm ν S ψ β G F + pinnedForm ν S ψ β G G := by
  let H (A B : C(Link d n → E,ℝ)) := fun U => A (theta (pin S U))*B (pin S U)*density ψ β (pin S U)
  have hi (A B : C(Link d n → E,ℝ)) : Integrable (H A B) (Measure.pi fun _ : Link d n => ν) :=
    integrable_pinnedForm ν S hψ β A B
  have he : H (t • F+G) (t • F+G) = fun U => t^2*H F F U+t*H F G U+t*H G F U+H G G U := by
    funext U
    simp only [H,ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_eq_mul]
    ring
  change (∫ U,H (t • F+G) (t • F+G) U ∂Measure.pi fun _ : Link d n => ν) = _
  rw [he]
  have h1 := integral_add (((hi F F).const_mul (t^2)).add ((hi F G).const_mul t) |>.add ((hi G F).const_mul t)) (hi G G)
  have h2 := integral_add ((hi F F).const_mul (t^2) |>.add ((hi F G).const_mul t)) ((hi G F).const_mul t)
  have h3 := integral_add ((hi F F).const_mul (t^2)) ((hi F G).const_mul t)
  simp only [Pi.add_apply] at h1 h2 h3
  rw [h1,h2,h3]
  simp only [integral_const_mul]
  rfl

/-- Reflection Cauchy--Schwarz for continuous half-local marks, with all
integrability obligations discharged on the compact link space. -/
theorem pinnedForm_sq_le (hν : ν.map Inv.inv=ν) (S : Finset (Link d n))
    (hS : ∀ l, reflectLink l∈S ↔ l∈S) {ψ : E → ℝ} (hψ : Continuous ψ) (β : ℝ)
    (hclass : ∀ g h, ψ (g*h*g⁻¹)=ψ h) (hinv : ∀ g, ψ g⁻¹=ψ g)
    (F G : C(Link d n → E,ℝ)) (hF : HalfLocal F) (hG : HalfLocal G) :
    pinnedForm ν S ψ β F G ^ 2 ≤ pinnedForm ν S ψ β F F * pinnedForm ν S ψ β G G := by
  have hp (t : ℝ) : 0 ≤ pinnedForm ν S ψ β F F*(t*t)+
      (2*pinnedForm ν S ψ β F G)*t+pinnedForm ν S ψ β G G := by
    have hl : HalfLocal (t • F+G) := by
      intro U V h
      simp only [ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_eq_mul,hF U V h,hG U V h]
    have h := pinnedForm_self_nonneg ν hν S hS ψ β hclass hinv (t • F+G) hl
    rw [pinnedForm_add_smul ν S hψ β,pinnedForm_comm ν hν S hS hψ β hclass hinv G F] at h
    nlinarith
  have h := discrim_le_zero hp
  dsimp [discrim] at h
  nlinarith

end RealReflection

namespace Frame
open StrongCouplingCrossing (step linkAt holonomy Plane)
variable {d n : ℕ}

def planeMap (e : Equiv.Perm (Fin (d+1))) (p : Plane (d+1)) : Plane (d+1) :=
  if h : e p.val.1 < e p.val.2 then ⟨(e p.val.1,e p.val.2),h⟩
  else ⟨(e p.val.2,e p.val.1),lt_of_le_of_ne (le_of_not_gt h)
    (Ne.symm (e.injective.ne (ne_of_lt p.property)))⟩

theorem planeMap_inv (e : Equiv.Perm (Fin (d+1))) (p : Plane (d+1)) :
    planeMap e.symm (planeMap e p) = p := by
  have hp := p.property
  by_cases h : e p.val.1 < e p.val.2
  · simp only [planeMap,h,↓reduceDIte,Equiv.symm_apply_apply,hp]
  · have h' : ¬ p.val.2 < p.val.1 := not_lt_of_ge hp.le
    simp only [planeMap,h,↓reduceDIte,Equiv.symm_apply_apply,h']

def planeEquiv (e : Equiv.Perm (Fin (d+1))) : Plane (d+1) ≃ Plane (d+1) :=
  ⟨planeMap e,planeMap e.symm,planeMap_inv e,by intro p; exact planeMap_inv e.symm p⟩

def site (e : Equiv.Perm (Fin (d+1))) (a : Site d n) : Site d n ≃ Site d n where
  toFun x := a + fun i => x (e.symm i)
  invFun y := fun i => (y-a) (e i)
  left_inv x := by funext i; simp
  right_inv y := by funext i; simp

@[simp] theorem site_apply (e : Equiv.Perm (Fin (d+1))) (a x : Site d n) (i : Fin (d+1)) :
    site e a x i = a i + x (e.symm i) := rfl

theorem site_add_step (e : Equiv.Perm (Fin (d+1))) (a x : Site d n) (μ : Fin (d+1)) :
    site e a (x+step μ) = site e a x + step (e μ) := by
  funext i
  have he : e.symm i = μ ↔ i = e μ := by rw [Equiv.symm_apply_eq]
  simp [site_apply,step,he,add_assoc]

def link (e : Equiv.Perm (Fin (d+1))) (a : Site d n) : Link d n ≃ Link d n :=
  (site e a).prodCongr e

def plaquette (e : Equiv.Perm (Fin (d+1))) (a : Site d n) : Plaquette d n ≃ Plaquette d n :=
  (site e a).prodCongr (planeEquiv e)

def field {E : Type*} (e : Equiv.Perm (Fin (d+1))) (a : Site d n)
    (U : Link d n → E) : Link d n → E := fun l => U (link e a l)

theorem plaquetteValue_field {E : Type*} [Group E] (e : Equiv.Perm (Fin (d+1)))
    (a : Site d n) (ψ : E → ℝ) (hinv : ∀ g, ψ g⁻¹ = ψ g)
    (p : Plaquette d n) (U : Link d n → E) :
    plaquetteValue ψ p (field e a U) = plaquetteValue ψ (plaquette e a p) U := by
  by_cases h : e p.2.val.1 < e p.2.val.2
  · simp [plaquetteValue,StrongCouplingTwist.holonomy,field,link,plaquette,planeEquiv,planeMap,
      h,linkAt,site_add_step]
  · have hprod :
      U (site e a p.1,e p.2.val.1) * U (site e a p.1+step (e p.2.val.1),e p.2.val.2) *
        (U (site e a p.1+step (e p.2.val.2),e p.2.val.1))⁻¹ * (U (site e a p.1,e p.2.val.2))⁻¹ =
        (U (site e a p.1,e p.2.val.2) * U (site e a p.1+step (e p.2.val.2),e p.2.val.1) *
          (U (site e a p.1+step (e p.2.val.1),e p.2.val.2))⁻¹ * (U (site e a p.1,e p.2.val.1))⁻¹)⁻¹ := by group
    simpa [plaquetteValue,StrongCouplingTwist.holonomy,field,link,plaquette,planeEquiv,planeMap,
      h,linkAt,site_add_step] using (congrArg ψ hprod).trans (hinv _)

theorem density_field {E : Type*} [Group E] (e : Equiv.Perm (Fin (d+1)))
    (a : Site d n) (ψ : E → ℝ) (hinv : ∀ g, ψ g⁻¹ = ψ g) (β : ℝ) (U : Link d n → E) :
    density ψ β (field e a U) = density ψ β U := by
  simp only [density,plaquetteValue_field e a ψ hinv]
  exact (plaquette e a).prod_comp (fun p => Real.exp (-β*plaquetteValue ψ p U))

theorem measurePreserving_field {E : Type*} [MeasurableSpace E] (ν : Measure E) [IsProbabilityMeasure ν]
    (e : Equiv.Perm (Fin (d+1))) (a : Site d n) :
    MeasurePreserving (field (E := E) e a) (Measure.pi fun _ : Link d n => ν)
      (Measure.pi fun _ : Link d n => ν) := by
  have hm := measurePreserving_piCongrLeft (fun _ : Link d n => ν) (link e a).symm
  convert hm using 1
  funext U l
  have hh := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Link d n => E)
    (link e a).symm U ((link e a) l)
  simpa [field] using hh.symm


end Frame

section ShiftedSkeleton
variable {d n : ℕ}

theorem val_neg_mod_two (z : ZMod (2*n+1+3)) : (-z).val%2=z.val%2 := by
  rw [neg_val]
  split_ifs <;> have hz := z.val_lt <;> omega

theorem val_add_mod_two (a z : ZMod (2*n+1+3)) :
    (a+z).val%2=(a.val+z.val)%2 := by
  rw [ZMod.val_add,Nat.mod_mod_of_dvd _ (show 2 ∣ 2*n+1+3 by omega)]

theorem val_sub_mod_two (a z : ZMod (2*n+1+3)) :
    (a-z).val%2=(a+z).val%2 := by
  rw [sub_eq_add_neg,val_add_mod_two,val_add_mod_two]
  have h := val_neg_mod_two z
  omega

/-- The same pinned skeleton in translated lattice coordinates. -/
def shiftedSkeleton (b : Site d n) : Finset (Link d n) :=
  univ.filter (fun l => ∀ i : Fin (d+1), i ≠ l.2 → (b i+l.1 i).val%2=0)

theorem mem_shiftedSkeleton_reflect (b : Site d n) (l : Link d n) :
    reflectLink l ∈ shiftedSkeleton b ↔ l∈shiftedSkeleton b := by
  have hf (k : Link d n) (hk : k ∈ shiftedSkeleton b) : reflectLink k∈shiftedSkeleton b := by
    simp only [shiftedSkeleton,mem_filter,mem_univ,true_and] at hk ⊢
    intro i hi
    change i ≠ k.2 at hi
    have hh := hk i hi
    by_cases hμ : k.2=0
    · have hi0 : i ≠ 0 := by simpa only [hμ] using hi
      simpa [reflectLink,hμ,reflectSite,hi0,StrongCouplingCrossing.step,Pi.sub_apply] using hh
    · by_cases hi0 : i=0
      · subst i
        simpa only [reflectLink,hμ,ite_false,reflectSite,ite_true,← sub_eq_add_neg,val_sub_mod_two] using hh
      · simpa [reflectLink,hμ,reflectSite,hi0] using hh
  exact ⟨fun h => by simpa only [reflectLink_involutive] using hf (reflectLink l) h,hf l⟩

theorem mem_skeleton_frame (e : Equiv.Perm (Fin (d+1))) (a : Site d n) (l : Link d n) :
    Frame.link e a l ∈ skeleton d n ↔ l∈shiftedSkeleton (fun i => a (e i)) := by
  simp only [skeleton,shiftedSkeleton,mem_filter,mem_univ,true_and]
  constructor
  · intro h i hi
    have he : e i ≠ e l.2 := e.injective.ne hi
    have hh := h (e i) he
    simpa [Frame.link,Frame.site_apply] using hh
  · intro h i hi
    have he : e.symm i ≠ l.2 := by intro he;apply hi;change i=e l.2;exact (Equiv.symm_apply_eq e).mp he
    have hh := h (e.symm i) he
    simpa [Frame.link,Frame.site_apply] using hh

theorem pin_field {E : Type*} [Group E] (e : Equiv.Perm (Fin (d+1))) (a : Site d n)
    (U : Link d n → E) :
    pin (shiftedSkeleton (fun i => a (e i))) (Frame.field e a U) =
      Frame.field e a (pin (skeleton d n) U) := by
  funext l
  simp only [pin,Frame.field,mem_skeleton_frame]

end ShiftedSkeleton

namespace Frame
section AffineReflection
variable {d n : ℕ}

def inverseField {E : Type*} (e : Equiv.Perm (Fin (d+1))) (a : Site d n)
    (U : Link d n → E) : Link d n → E := fun l => U ((link e a).symm l)

@[simp] theorem field_inverseField {E : Type*} (e : Equiv.Perm (Fin (d+1))) (a : Site d n)
    (U : Link d n → E) : field e a (inverseField e a U)=U := by
  funext l
  simp only [field,inverseField,Equiv.symm_apply_apply]

@[simp] theorem inverseField_field {E : Type*} (e : Equiv.Perm (Fin (d+1))) (a : Site d n)
    (U : Link d n → E) : inverseField e a (field e a U)=U := by
  funext l
  simp only [field,inverseField,Equiv.apply_symm_apply]

@[fun_prop] theorem continuous_field {E : Type*} [TopologicalSpace E]
    (e : Equiv.Perm (Fin (d+1))) (a : Site d n) : Continuous (field (E := E) e a) := by
  unfold field
  fun_prop

@[fun_prop] theorem continuous_inverseField {E : Type*} [TopologicalSpace E]
    (e : Equiv.Perm (Fin (d+1))) (a : Site d n) : Continuous (inverseField (E := E) e a) := by
  unfold inverseField
  fun_prop

theorem measurePreserving_inverseField {E : Type*} [MeasurableSpace E] (ν : Measure E)
    [IsProbabilityMeasure ν] (e : Equiv.Perm (Fin (d+1))) (a : Site d n) :
    MeasurePreserving (inverseField (E := E) e a) (Measure.pi fun _ : Link d n => ν)
      (Measure.pi fun _ : Link d n => ν) := by
  have hm := measurePreserving_piCongrLeft (fun _ : Link d n => ν) (link e a)
  convert hm using 1
  funext U l
  have hh := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Link d n => E)
    (link e a) U ((link e a).symm l)
  simpa [inverseField] using hh.symm

theorem density_inverseField {E : Type*} [Group E] (e : Equiv.Perm (Fin (d+1))) (a : Site d n)
    (ψ : E → ℝ) (hinv : ∀ g, ψ g⁻¹=ψ g) (β : ℝ) (U : Link d n → E) :
    density ψ β (inverseField e a U)=density ψ β U := by
  have h := density_field e a ψ hinv β (inverseField e a U)
  simpa only [field_inverseField] using h.symm

theorem pin_inverseField {E : Type*} [Group E] (e : Equiv.Perm (Fin (d+1))) (a : Site d n)
    (U : Link d n → E) :
    pin (skeleton d n) (inverseField e a U) =
      inverseField e a (pin (shiftedSkeleton (fun i => a (e i))) U) := by
  have h := pin_field e a (inverseField e a U)
  have hh := congrArg (inverseField e a) h
  simpa only [field_inverseField,inverseField_field] using hh.symm

/-- Reflection about the coordinate plane selected by a lattice frame. -/
def affineTheta {E : Type*} [Group E] (e : Equiv.Perm (Fin (d+1))) (a : Site d n)
    (U : Link d n → E) : Link d n → E := inverseField e a (theta (field e a U))

@[simp] theorem affineTheta_inverseField {E : Type*} [Group E]
    (e : Equiv.Perm (Fin (d+1))) (a : Site d n) (U : Link d n → E) :
    affineTheta e a (inverseField e a U)=inverseField e a (theta U) := by
  simp only [affineTheta,field_inverseField]

@[simp] theorem affineTheta_involutive {E : Type*} [Group E]
    (e : Equiv.Perm (Fin (d+1))) (a : Site d n) (U : Link d n → E) :
    affineTheta e a (affineTheta e a U)=U := by
  simp only [affineTheta,field_inverseField,theta_involutive,inverseField_field]

variable {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [MeasurableSpace E] [BorelSpace E] [CompactSpace E] [SecondCountableTopology E]

@[fun_prop] theorem continuous_affineTheta (e : Equiv.Perm (Fin (d+1))) (a : Site d n) :
    Continuous (affineTheta (E := E) e a) := by
  unfold affineTheta
  fun_prop

def pullMark (e : Equiv.Perm (Fin (d+1))) (a : Site d n) (F : C(Link d n → E,ℝ)) :
    C(Link d n → E,ℝ) := ⟨fun U => F (inverseField e a U),F.continuous.comp (continuous_inverseField e a)⟩

def affineForm (ν : Measure E) (e : Equiv.Perm (Fin (d+1))) (a : Site d n)
    (ψ : E → ℝ) (β : ℝ) (F G : C(Link d n → E,ℝ)) : ℝ :=
  ∫ U, F (affineTheta e a (pin (skeleton d n) U))*G (pin (skeleton d n) U)*
    density ψ β (pin (skeleton d n) U) ∂Measure.pi (fun _ : Link d n => ν)

theorem affineForm_eq (ν : Measure E) [IsProbabilityMeasure ν]
    (e : Equiv.Perm (Fin (d+1))) (a : Site d n) {ψ : E → ℝ} (hψ : Continuous ψ)
    (hinv : ∀ g, ψ g⁻¹=ψ g) (β : ℝ) (F G : C(Link d n → E,ℝ)) :
    affineForm ν e a ψ β F G = pinnedForm ν (shiftedSkeleton (fun i => a (e i))) ψ β
      (pullMark e a F) (pullMark e a G) := by
  have hc : Continuous (fun U : Link d n → E =>
      F (affineTheta e a (pin (skeleton d n) U))*G (pin (skeleton d n) U)*
        density ψ β (pin (skeleton d n) U)) := by fun_prop
  have hm := measurePreserving_inverseField (d := d) (n := n) ν e a
  have he := integral_map_of_stronglyMeasurable (μ := Measure.pi fun _ : Link d n => ν)
    hm.measurable hc.stronglyMeasurable
  rw [hm.map_eq] at he
  unfold affineForm
  rw [he]
  simp only [pin_inverseField,affineTheta_inverseField,density_inverseField e a ψ hinv β]
  rfl

/-- Reflection Cauchy--Schwarz at every translated coordinate plane of the
skeleton-pinned Wilson model. -/
theorem affineForm_sq_le (ν : Measure E) [IsProbabilityMeasure ν] (hν : ν.map Inv.inv=ν)
    (e : Equiv.Perm (Fin (d+1))) (a : Site d n) {ψ : E → ℝ} (hψ : Continuous ψ)
    (hclass : ∀ g h, ψ (g*h*g⁻¹)=ψ h) (hinv : ∀ g, ψ g⁻¹=ψ g) (β : ℝ)
    (F G : C(Link d n → E,ℝ))
    (hF : HalfLocal (pullMark e a F)) (hG : HalfLocal (pullMark e a G)) :
    affineForm ν e a ψ β F G ^ 2 ≤ affineForm ν e a ψ β F F * affineForm ν e a ψ β G G := by
  simp only [affineForm_eq ν e a hψ hinv β]
  exact pinnedForm_sq_le ν hν _ (mem_shiftedSkeleton_reflect _) hψ β hclass hinv
    (pullMark e a F) (pullMark e a G) hF hG

end AffineReflection

section AffineGeometry
open StrongCouplingCrossing (step linkAt)
variable {d n : ℕ}

def reflectedSite (axis : Fin (d+1)) (a : ZMod (2*n+1+3)) (x : Site d n) : Site d n :=
  fun i => if i=axis then 2*a-x i else x i

def reflectedLink (axis : Fin (d+1)) (a : ZMod (2*n+1+3)) (l : Link d n) : Link d n :=
  (if l.2=axis then reflectedSite axis a l.1-step axis else reflectedSite axis a l.1,l.2)

def reflectedPlaquette (axis : Fin (d+1)) (a : ZMod (2*n+1+3)) (p : Plaquette d n) : Plaquette d n :=
  (if axis=p.2.val.1 ∨ axis=p.2.val.2 then reflectedSite axis a p.1-step axis else reflectedSite axis a p.1,p.2)

theorem link_conjugate_reflection (e : Equiv.Perm (Fin (d+1))) (a : Site d n) (l : Link d n) :
    link e a (reflectLink ((link e a).symm l)) = reflectedLink (e 0) (a (e 0)) l := by
  apply Prod.ext
  · funext i
    have he : e.symm l.2=0 ↔ l.2=e 0 := by rw [Equiv.symm_apply_eq]
    have hi : e.symm i=0 ↔ i=e 0 := by rw [Equiv.symm_apply_eq]
    by_cases hl : l.2=e 0 <;> by_cases hι : i=e 0 <;>
      simp [link,site,reflectLink,reflectSite,reflectedLink,reflectedSite,he,hi,hl,hι,step]
    all_goals ring
  · simp [link,reflectedLink]

theorem affineTheta_apply {E : Type*} [Group E] (e : Equiv.Perm (Fin (d+1)))
    (a : Site d n) (U : Link d n → E) (l : Link d n) :
    affineTheta e a U l = if l.2=e 0 then (U (reflectedLink (e 0) (a (e 0)) l))⁻¹
      else U (reflectedLink (e 0) (a (e 0)) l) := by
  have he : ((link e a).symm l).2=0 ↔ l.2=e 0 := by change e.symm l.2=0 ↔ _;rw [Equiv.symm_apply_eq]
  simp only [affineTheta,inverseField,theta,field,he,link_conjugate_reflection]

theorem reflectedSite_add_step (axis μ : Fin (d+1)) (a : ZMod (2*n+1+3)) (x : Site d n) :
    reflectedSite axis a (x+step μ) = if μ=axis then reflectedSite axis a x-step μ
      else reflectedSite axis a x+step μ := by
  funext i
  by_cases hμ : μ=axis <;> by_cases hi : i=axis <;> by_cases hj : i=μ <;>
    simp_all [reflectedSite,step,Pi.sub_apply,Pi.add_apply]
  all_goals ring

theorem reflectedLink_linkAt_first (axis : Fin (d+1)) (a : ZMod (2*n+1+3))
    (p : Plaquette d n) (hμ : axis=p.2.val.1) :
    (reflectedLink axis a (linkAt p 0)=linkAt (reflectedPlaquette axis a p) 0) ∧
    (reflectedLink axis a (linkAt p 1)=linkAt (reflectedPlaquette axis a p) 3) ∧
    (reflectedLink axis a (linkAt p 2)=linkAt (reflectedPlaquette axis a p) 2) ∧
    (reflectedLink axis a (linkAt p 3)=linkAt (reflectedPlaquette axis a p) 1) := by
  have hn : p.2.val.2 ≠ p.2.val.1 := ne_of_gt p.2.property
  subst axis
  simp [reflectedLink,reflectedPlaquette,linkAt,reflectedSite_add_step,hn,Ne.symm hn]
  abel

theorem reflectedLink_linkAt_second (axis : Fin (d+1)) (a : ZMod (2*n+1+3))
    (p : Plaquette d n) (hν : axis=p.2.val.2) :
    (reflectedLink axis a (linkAt p 0)=linkAt (reflectedPlaquette axis a p) 2) ∧
    (reflectedLink axis a (linkAt p 1)=linkAt (reflectedPlaquette axis a p) 1) ∧
    (reflectedLink axis a (linkAt p 2)=linkAt (reflectedPlaquette axis a p) 0) ∧
    (reflectedLink axis a (linkAt p 3)=linkAt (reflectedPlaquette axis a p) 3) := by
  have hn : p.2.val.1 ≠ p.2.val.2 := ne_of_lt p.2.property
  subst axis
  simp [reflectedLink,reflectedPlaquette,linkAt,reflectedSite_add_step,hn,Ne.symm hn]
  abel

theorem reflectedLink_linkAt_other (axis : Fin (d+1)) (a : ZMod (2*n+1+3))
    (p : Plaquette d n) (hμ : axis≠p.2.val.1) (hν : axis≠p.2.val.2) (i : Fin 4) :
    reflectedLink axis a (linkAt p i)=linkAt (reflectedPlaquette axis a p) i := by
  fin_cases i <;>
    simp [reflectedLink,reflectedPlaquette,linkAt,reflectedSite_add_step,hμ,hν,Ne.symm hμ,Ne.symm hν]

theorem plaquetteValue_affineTheta {E : Type*} [Group E]
    (e : Equiv.Perm (Fin (d+1))) (a : Site d n) (ψ : E → ℝ)
    (hclass : ∀ g h, ψ (g*h*g⁻¹)=ψ h) (hinv : ∀ g, ψ g⁻¹=ψ g)
    (p : Plaquette d n) (U : Link d n → E) :
    plaquetteValue ψ p (affineTheta e a U) =
      plaquetteValue ψ (reflectedPlaquette (e 0) (a (e 0)) p) U := by
  by_cases hμ : e 0=p.2.val.1
  · have hν : p.2.val.2 ≠ e 0 := by rw [hμ];exact ne_of_gt p.2.property
    obtain ⟨h0,h1,h2,h3⟩ := reflectedLink_linkAt_first (e 0) (a (e 0)) p hμ
    let q := reflectedPlaquette (e 0) (a (e 0)) p
    have he : StrongCouplingTwist.holonomy (fun i => affineTheta e a U (linkAt p i)) =
        (U (linkAt q 0))⁻¹ * (StrongCouplingTwist.holonomy (fun i => U (linkAt q i)))⁻¹ *
          ((U (linkAt q 0))⁻¹)⁻¹ := by
      simp only [StrongCouplingTwist.holonomy,affineTheta_apply,
        show (linkAt p 0).2=p.2.val.1 from rfl,show (linkAt p 1).2=p.2.val.2 from rfl,
        show (linkAt p 2).2=p.2.val.1 from rfl,show (linkAt p 3).2=p.2.val.2 from rfl,
        ← hμ,hν,ite_true,ite_false,h0,h1,h2,h3]
      dsimp [q]
      group
    exact (congrArg ψ he).trans ((hclass _ _).trans (hinv _))
  · by_cases hν : e 0=p.2.val.2
    · obtain ⟨h0,h1,h2,h3⟩ := reflectedLink_linkAt_second (e 0) (a (e 0)) p hν
      let q := reflectedPlaquette (e 0) (a (e 0)) p
      have he : StrongCouplingTwist.holonomy (fun i => affineTheta e a U (linkAt p i)) =
          (U (linkAt q 3))⁻¹ * (StrongCouplingTwist.holonomy (fun i => U (linkAt q i)))⁻¹ *
            ((U (linkAt q 3))⁻¹)⁻¹ := by
        simp only [StrongCouplingTwist.holonomy,affineTheta_apply,
          show (linkAt p 0).2=p.2.val.1 from rfl,show (linkAt p 1).2=p.2.val.2 from rfl,
          show (linkAt p 2).2=p.2.val.1 from rfl,show (linkAt p 3).2=p.2.val.2 from rfl,
          Ne.symm hμ,← hν,ite_true,ite_false,h0,h1,h2,h3]
        dsimp [q]
        group
      exact (congrArg ψ he).trans ((hclass _ _).trans (hinv _))
    · unfold plaquetteValue StrongCouplingTwist.holonomy
      simp only [affineTheta_apply,
        show (linkAt p 0).2=p.2.val.1 from rfl,show (linkAt p 1).2=p.2.val.2 from rfl,
        show (linkAt p 2).2=p.2.val.1 from rfl,show (linkAt p 3).2=p.2.val.2 from rfl,
        Ne.symm hμ,Ne.symm hν,ite_false,reflectedLink_linkAt_other (e 0) (a (e 0)) p hμ hν]

end AffineGeometry
end Frame

namespace Cell
open StrongCouplingCrossing (step)
variable {d n : ℕ}

/-- Reflection of unit cubes: the base point is shifted by one relative to the
site reflection plane. -/
def reflect (axis : Fin (d+1)) (a : ZMod (2*n+1+3)) (x : Site d n) : Site d n :=
  fun i => if i=axis then 2*a-1-x i else x i

@[simp] theorem reflect_involutive (axis : Fin (d+1)) (a : ZMod (2*n+1+3))
    (x : Site d n) : reflect axis a (reflect axis a x) = x := by
  funext i
  by_cases hi : i=axis <;> simp [reflect,hi]

def reflection (axis : Fin (d+1)) (a : ZMod (2*n+1+3)) : Site d n ≃ Site d n :=
  ⟨reflect axis a,reflect axis a,reflect_involutive axis a,reflect_involutive axis a⟩

def half (axis : Fin (d+1)) (a : ZMod (2*n+1+3)) (x : Site d n) : Bool :=
  decide ((x axis-a).val < n+2)

theorem half_reflect (axis : Fin (d+1)) (a : ZMod (2*n+1+3)) (x : Site d n) :
    half axis a (reflect axis a x) = !half axis a x := by
  have he : (reflect axis a x) axis-a = -(x axis-a)-1 := by simp [reflect];ring
  simp only [half,he,neg_sub_one_val]
  rw [← decide_not]
  congr 1
  apply propext
  have hx := (x axis-a).val_lt
  omega

theorem reflect_add_step (axis μ : Fin (d+1)) (a : ZMod (2*n+1+3)) (x : Site d n) :
    reflect axis a (x+step μ) = if μ=axis then reflect axis a x-step μ else reflect axis a x+step μ := by
  funext i
  by_cases hμ : μ=axis <;> by_cases hi : i=axis <;> by_cases hj : i=μ <;>
    simp_all [reflect,step,Pi.sub_apply,Pi.add_apply]
  all_goals ring

def Adjacent (x y : Site d n) : Prop := ∃ μ : Fin (d+1), y=x+step μ ∨ x=y+step μ

theorem adjacent_reflect (axis : Fin (d+1)) (a : ZMod (2*n+1+3)) (x y : Site d n) :
    Adjacent (reflect axis a x) (reflect axis a y) ↔ Adjacent x y := by
  have hf (x y : Site d n) (h : Adjacent x y) : Adjacent (reflect axis a x) (reflect axis a y) := by
    obtain ⟨μ,h|h⟩ := h
    · subst y
      refine ⟨μ,?_⟩
      by_cases he : μ=axis
      · right
        rw [reflect_add_step,if_pos he]
        abel
      · left
        simp [reflect_add_step,he]
    · subst x
      refine ⟨μ,?_⟩
      by_cases he : μ=axis
      · left
        rw [reflect_add_step,if_pos he]
        abel
      · right
        simp [reflect_add_step,he]
  exact ⟨fun h => by simpa only [reflect_involutive] using hf _ _ h,hf x y⟩

theorem crossed_coordinate (z : ZMod (2*n+1+3))
    (h : decide (z.val<n+2) ≠ decide ((z+1).val<n+2)) : z+1 = -z-1 := by
  apply ZMod.val_injective
  rw [neg_sub_one_val]
  have hz := z.val_lt
  haveI : Fact (1 < 2*n+1+3) := ⟨by omega⟩
  have h1 : (1 : ZMod (2*n+1+3)).val=1 := ZMod.val_one _
  by_cases hb : z.val+1 < 2*n+1+3
  · have he := ZMod.val_add_of_lt (a := z) (b := (1 : ZMod (2*n+1+3))) (by omega)
    rw [h1] at he
    rw [he] at h ⊢
    have hc : ¬ (z.val<n+2 ↔ z.val+1<n+2) := fun hh => h (decide_eq_decide.mpr hh)
    omega
  · have he := ZMod.val_add_of_le (a := z) (b := (1 : ZMod (2*n+1+3))) (by omega)
    rw [h1] at he
    rw [he]
    omega

theorem crossed_neighbors (axis : Fin (d+1)) (a : ZMod (2*n+1+3))
    (x y : Site d n) (hxy : Adjacent x y) (h : half axis a x ≠ half axis a y) :
    y=reflect axis a x := by
  have hf (x : Site d n) (μ : Fin (d+1))
      (h : half axis a x ≠ half axis a (x+step μ)) : x+step μ=reflect axis a x := by
    have hμ : μ=axis := by
      by_contra hn
      apply h
      simp [half,step,Ne.symm hn]
    subst μ
    have hc : decide ((x axis-a).val<n+2) ≠ decide (((x axis-a)+1).val<n+2) := by
      simpa [half,step,add_sub_assoc,sub_add_eq_add_sub] using h
    have hv := crossed_coordinate (x axis-a) hc
    funext i
    by_cases hi : i=axis
    · subst i
      simp only [Pi.add_apply,step,ite_true,reflect]
      linear_combination hv
    · simp [reflect,step,hi]
  obtain ⟨μ,hxy|hxy⟩ := hxy
  · subst y
    exact hf x μ h
  · subst x
    have he := hf y μ h.symm
    simpa only [reflect_involutive] using (congrArg (reflect axis a) he).symm

/-- Unit coordinate translations connect the finite torus. -/
theorem constant_of_step {A : Type*} (f : Site d n → A)
    (hf : ∀ x μ, f (x+step μ) = f x) : ∃ b, f=fun _ => b := by
  have hnat (x : Site d n) (μ : Fin (d+1)) (k : ℕ) : f (x+k • step μ)=f x := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [succ_nsmul,← add_assoc,hf,ih]
  have hsingle (x : Site d n) (μ : Fin (d+1)) (z : ZMod (2*n+1+3)) :
      f (x+Pi.single μ z) = f x := by
    have he : (Pi.single μ z : Site d n) = z.val • step μ := by
      funext i
      by_cases hi : i=μ
      · subst i
        simp [step,Pi.single_apply,nsmul_eq_mul]
      · simp [step,Pi.single_apply,hi,Ne.symm hi]
    rw [he,hnat]
  have hsum (z : Site d n) (s : Finset (Fin (d+1))) (x : Site d n) :
      f (x+∑ i∈s,Pi.single i (z i))=f x := by
    induction s using Finset.induction_on generalizing x with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi,← add_assoc,ih,hsingle]
  refine ⟨f 0,?_⟩
  funext x
  have he := hsum x Finset.univ 0
  simpa only [Finset.univ_sum_single,zero_add] using he

/-- Every nonconstant binary source pattern has a neighboring disagreement. -/
theorem exists_step_disagreement (σ : Site d n → Bool)
    (hσ : ¬∃ b, σ=fun _ => b) : ∃ x μ, σ x ≠ σ (x+step μ) := by
  by_contra! h
  apply hσ
  exact constant_of_step σ (fun x μ => (h x μ).symm)

/-- The cut just after a cell separates it from its forward neighbor. -/
theorem step_crosses (x : Site d n) (μ : Fin (d+1)) :
    half μ (x μ+1) x ≠ half μ (x μ+1) (x+step μ) := by
  have he : x μ-(x μ+1) = (-1 : ZMod (2*n+1+3)) := by ring
  have h0 : (x+(step μ : Site d n)) μ-(x μ+1)=0 := by simp [step]
  have hv : (-1 : ZMod (2*n+1+3)).val=2*n+3 := by
    simpa using (neg_sub_one_val (0 : ZMod (2*n+1+3)))
  simp only [half,he,h0,ZMod.val_zero,hv]
  have h₁ : ¬2*n+3<n+2 := by omega
  have h₂ : 0<n+2 := by omega
  simp [h₁,h₂]


end Cell

namespace Dissemination
open StrongCouplingCrossing (step linkAt)
variable {d n : ℕ}

/-- Parity records the orientation of a reflected unit cube. -/
def parity (z : ZMod (2*n+1+3)) : Fin 2 := ⟨z.val%2,Nat.mod_lt _ (by decide)⟩

theorem parity_reflection (a z : ZMod (2*n+1+3)) :
    (2*a-1-z).val%2 = 1-z.val%2 := by
  have he : 2*a-1-z = (a+a)+((-1)+(-z)) := by ring
  rw [he]
  have h1 := val_add_mod_two (a+a) ((-1)+(-z))
  have h2 := val_add_mod_two a a
  have h3 := val_add_mod_two (-1 : ZMod (2*n+1+3)) (-z)
  have h4 := val_neg_mod_two z
  have h5 : (-1 : ZMod (2*n+1+3)).val%2=1 := by
    rw [val_neg_mod_two,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt (show 1<2*n+1+3 by omega)]
  have hz := Nat.mod_lt z.val (by decide : 0<2)
  omega

/-- The reflected copy of one original plaquette in a specified unit cube.
Transverse corners alternate, while the two plaquette directions span the cube. -/
def mark (p : Plaquette d n) (x : Site d n) : Plaquette d n :=
  (fun i => if i=p.2.val.1 ∨ i=p.2.val.2 then x i else
    x i + ((parity (x i-p.1 i)).val : ZMod (2*n+1+3)),p.2)

@[simp] theorem mark_base (p : Plaquette d n) : mark p p.1=p := by
  apply Prod.ext
  · funext i
    simp [mark,parity]
  · rfl

/-- Equal orientation and site parity identify the same reflected plaquette. -/
lemma mark_eq_of_orientation_parity {d n : ℕ} (p q : Plaquette d n)
    (ho : q.2=p.2) (hp : ∀i,parity (q.1 i)=parity (p.1 i)) : mark p q.1=q := by
  apply Prod.ext
  · funext i
    simp only [mark]
    split_ifs
    · rfl
    · have h := congrArg Fin.val (hp i)
      dsimp only [parity] at h ⊢
      have hz : (q.1 i-p.1 i).val%2=0 := by
        rw [val_sub_mod_two,val_add_mod_two]
        have h1 := Nat.mod_lt (p.1 i).val (by decide : 0<2)
        omega
      simp only [hz,Nat.cast_zero,add_zero]
  · exact ho.symm

theorem mark_reflect (p : Plaquette d n) (axis : Fin (d+1)) (a : ZMod (2*n+1+3))
    (x : Site d n) :
    Frame.reflectedPlaquette axis a (mark p x)=mark p (Cell.reflect axis a x) := by
  apply Prod.ext
  · funext i
    by_cases hi : i=axis
    · subst i
      by_cases hp : axis=p.2.val.1 ∨ axis=p.2.val.2
      · simp [Frame.reflectedPlaquette,Frame.reflectedSite,mark,Cell.reflect,step,hp]
        ring
      · have he : (2*a-1-x axis)-p.1 axis=2*(a-p.1 axis)-1-(x axis-p.1 axis) := by ring
        have hh := parity_reflection (a-p.1 axis) (x axis-p.1 axis)
        rw [← he] at hh
        simp only [Frame.reflectedPlaquette,mark,hp,ite_false,Frame.reflectedSite,Cell.reflect,
          ite_true,parity,hh]
        have hb : (x axis-p.1 axis).val%2=0 ∨ (x axis-p.1 axis).val%2=1 := by omega
        rcases hb with hb | hb <;> rw [hb] <;> norm_num <;> ring
    · by_cases hp : axis=p.2.val.1 ∨ axis=p.2.val.2 <;>
        simp [Frame.reflectedPlaquette,Frame.reflectedSite,mark,Cell.reflect,step,hi,hp]
  · rfl

theorem value_reflect {E : Type*} [Group E] (p : Plaquette d n)
    (e : Equiv.Perm (Fin (d+1))) (a : Site d n) (ψ : E → ℝ)
    (hclass : ∀ g h, ψ (g*h*g⁻¹)=ψ h) (hinv : ∀ g, ψ g⁻¹=ψ g)
    (x : Site d n) (U : Link d n → E) :
    plaquetteValue ψ (mark p x) (Frame.affineTheta e a U) =
      plaquetteValue ψ (mark p (Cell.reflect (e 0) (a (e 0)) x)) U := by
  rw [Frame.plaquetteValue_affineTheta e a ψ hclass hinv,mark_reflect]

theorem links_in_cube (p : Plaquette d n) (x : Site d n) (j : Fin 4) (i : Fin (d+1)) :
    ((linkAt (mark p x) j).1 i=x i ∨ (linkAt (mark p x) j).1 i=x i+1) ∧
    (((linkAt (mark p x) j).1+(step (linkAt (mark p x) j).2 : Site d n)) i=x i ∨
      ((linkAt (mark p x) j).1+(step (linkAt (mark p x) j).2 : Site d n)) i=x i+1) := by
  have hm : p.2.val.1 ≠ p.2.val.2 := ne_of_lt p.2.property
  have hb : (x i-p.1 i).val%2=0 ∨ (x i-p.1 i).val%2=1 := by omega
  fin_cases j <;> by_cases hi : i=p.2.val.1 <;> by_cases hj : i=p.2.val.2 <;>
    rcases hb with hb | hb <;> simp_all [linkAt,mark,parity,step]

theorem symm_link_origin_zero (e : Equiv.Perm (Fin (d+1))) (a : Site d n) (l : Link d n) :
    ((Frame.link e a).symm l).1 0=l.1 (e 0)-a (e 0) := rfl

theorem symm_link_endpoint_zero (e : Equiv.Perm (Fin (d+1))) (a : Site d n) (l : Link d n) :
    (((Frame.link e a).symm l).1+(step ((Frame.link e a).symm l).2 : Site d n)) 0=
      (l.1+(step l.2 : Site d n)) (e 0)-a (e 0) := by
  have he : (0 : Fin (d+1))=e.symm l.2 ↔ e 0=l.2 := by rw [Equiv.eq_symm_apply]
  change (l.1 (e 0)-a (e 0))+(if (0 : Fin (d+1))=e.symm l.2 then 1 else 0) =
    (l.1 (e 0)+(if e 0=l.2 then 1 else 0))-a (e 0)
  simp only [he]
  ring

theorem closedHalf_mark_link (p : Plaquette d n) (e : Equiv.Perm (Fin (d+1))) (a : Site d n)
    (x : Site d n) (hx : Cell.half (e 0) (a (e 0)) x=true) (j : Fin 4) :
    closedHalf ((Frame.link e a).symm (linkAt (mark p x) j)) := by
  have hx' : (x (e 0)-a (e 0)).val<n+2 := by simpa only [Cell.half,decide_eq_true_eq] using hx
  have hb (z : ZMod (2*n+1+3)) (hz : z=x (e 0) ∨ z=x (e 0)+1) : (z-a (e 0)).val≤n+2 := by
    rcases hz with rfl | rfl
    · exact hx'.le
    · have he : x (e 0)+1-a (e 0)=(x (e 0)-a (e 0))+1 := by ring
      rw [he,val_add_one_of_lt_half _ hx']
      omega
  rcases links_in_cube p x j (e 0) with ⟨ho,he⟩
  unfold closedHalf
  rw [symm_link_origin_zero,symm_link_endpoint_zero]
  exact ⟨hb _ ho,hb _ he⟩

theorem halfLocal_value {E : Type*} [Group E] (p : Plaquette d n)
    (e : Equiv.Perm (Fin (d+1))) (a : Site d n) (ψ : E → ℝ)
    (x : Site d n) (hx : Cell.half (e 0) (a (e 0)) x=true) :
    HalfLocal (fun U : Link d n → E => plaquetteValue ψ (mark p x) (Frame.inverseField e a U)) := by
  intro U V h
  have hv : (fun j : Fin 4 => Frame.inverseField e a U (linkAt (mark p x) j)) =
      fun j : Fin 4 => Frame.inverseField e a V (linkAt (mark p x) j) := by
    funext j
    exact h _ (closedHalf_mark_link p e a x hx j)
  exact congrArg (fun v : Fin 4 → E => ψ (StrongCouplingTwist.holonomy v)) hv

/-- A source location together with its orientation bits determines its cell. -/
theorem encoding_injective (p : Plaquette d n) :
    Function.Injective (fun x : Site d n => ((fun i => parity (x i-p.1 i)),mark p x)) := by
  intro x y h
  have hp := congrArg Prod.fst h
  have hm := congrArg (fun z : (Fin (d+1) → Fin 2) × Plaquette d n => z.2.1) h
  funext i
  have hi := congrFun hm i
  by_cases hc : i=p.2.val.1 ∨ i=p.2.val.2
  · simpa only [mark,hc,ite_true] using hi
  · have hb := congrArg (fun f : Fin (d+1) → Fin 2 => (f i).val) hp
    simp only [mark,hc,ite_false] at hi
    rw [hb] at hi
    exact add_right_cancel hi

theorem sum_mark_le {E : Type*} [Group E] (p : Plaquette d n) (ψ : E → ℝ)
    (hψ : ∀ g, 0≤ψ g) (U : Link d n → E) :
    (∑ x : Site d n,plaquetteValue ψ (mark p x) U) ≤
      (2:ℝ)^(d+1) * ∑ q : Plaquette d n,plaquetteValue ψ q U := by
  have h : (∑ x : Site d n,plaquetteValue ψ (mark p x) U) ≤
      ∑ z : (Fin (d+1) → Fin 2) × Plaquette d n,plaquetteValue ψ z.2 U := by
    apply Finset.sum_le_sum_of_injOn (fun x : Site d n => ((fun i => parity (x i-p.1 i)),mark p x))
    · exact fun x _ y _ h => encoding_injective p h
    · exact Finset.subset_univ _
    · exact fun _ _ => le_rfl
    · exact fun z _ _ => hψ _
  simpa only [Fintype.sum_prod_type,sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat] using h

end Dissemination

end Lattice

namespace Chessboard
variable {I : Type*} [Fintype I]

def edgeDefect (R : I → I → Prop) (σ : I → Bool) (e : I × I) : ℕ :=
  if R e.1 e.2 ∧ σ e.1 ≠ σ e.2 then 1 else 0

def disagreement (R : I → I → Prop) (σ : I → Bool) : ℕ := ∑ e, edgeDefect R σ e

def fold (θ : I ≃ I) (h : I → Bool) (side : Bool) (σ : I → Bool) (x : I) : Bool :=
  if h x = side then σ x else σ (θ x)

theorem fold_edge_le (R : I → I → Prop) (θ : I ≃ I)
    (hθ : Function.Involutive θ) (h : I → Bool)
    (hh : ∀ x, h (θ x) = !h x)
    (hR : ∀ x y, R (θ x) (θ y) ↔ R x y)
    (hcross : ∀ x y, R x y → h x ≠ h y → y = θ x)
    (σ : I → Bool) (x y : I) :
    edgeDefect R (fold θ h true σ) (x,y) + edgeDefect R (fold θ h false σ) (x,y) ≤
      edgeDefect R σ (x,y) + edgeDefect R σ (θ x,θ y) := by
  by_cases hr : R x y
  · by_cases hc : h x = h y
    · cases hx : h x <;> have hy : h y = h x := hc.symm <;>
        simp [edgeDefect,fold,hr,hR,hx,hy,Nat.add_comm]
    · have he := hcross x y hr hc
      subst y
      cases hx : h x <;> simp [edgeDefect,fold,hr,hh,hθ x,hx]
  · simp [edgeDefect,hr,hR]

theorem fold_edge_lt (R : I → I → Prop) (θ : I ≃ I)
    (hθ : Function.Involutive θ) (h : I → Bool)
    (hh : ∀ x, h (θ x) = !h x)
    (hR : ∀ x y, R (θ x) (θ y) ↔ R x y)
    (hcross : ∀ x y, R x y → h x ≠ h y → y = θ x)
    (σ : I → Bool) (x y : I) (hr : R x y) (hc : h x ≠ h y) (hs : σ x ≠ σ y) :
    edgeDefect R (fold θ h true σ) (x,y) + edgeDefect R (fold θ h false σ) (x,y) <
      edgeDefect R σ (x,y) + edgeDefect R σ (θ x,θ y) := by
  have he := hcross x y hr hc
  subst y
  cases hx : h x <;> simp [edgeDefect,fold,hr,hh,hθ x,hx,hs]

/-- Folding either half removes every disagreement crossing the two reflection
planes. An actual crossed disagreement makes the sum of defects decrease. -/
theorem disagreement_fold_descent (R : I → I → Prop) (θ : I ≃ I)
    (hθ : Function.Involutive θ) (h : I → Bool)
    (hh : ∀ x, h (θ x) = !h x)
    (hR : ∀ x y, R (θ x) (θ y) ↔ R x y)
    (hcross : ∀ x y, R x y → h x ≠ h y → y = θ x)
    (σ : I → Bool) (hw : ∃ x y, R x y ∧ h x ≠ h y ∧ σ x ≠ σ y) :
    disagreement R (fold θ h true σ) + disagreement R (fold θ h false σ) <
      2 * disagreement R σ := by
  have hsum : (∑ e : I×I, (edgeDefect R (fold θ h true σ) e +
      edgeDefect R (fold θ h false σ) e)) <
      ∑ e : I×I, (edgeDefect R σ e + edgeDefect R σ (θ e.1,θ e.2)) := by
    apply Finset.sum_lt_sum
    · intro e _
      exact fold_edge_le R θ hθ h hh hR hcross σ e.1 e.2
    · obtain ⟨x,y,hr,hc,hs⟩ := hw
      exact ⟨(x,y),Finset.mem_univ _,fold_edge_lt R θ hθ h hh hR hcross σ x y hr hc hs⟩
  have he : (∑ e : I×I, edgeDefect R σ (θ e.1,θ e.2)) = disagreement R σ :=
    (θ.prodCongr θ).sum_comp (edgeDefect R σ)
  simpa only [sum_add_distrib,he,disagreement,two_mul] using hsum


/-- A finite reflection argument: a maximizing pattern of least defect must
be constant. This is the logarithmic form of binary-source dissemination. -/
theorem bound_of_reflection_descent {I : Type*} [Fintype I] [Nonempty I]
    (score : (I → Bool) → ℝ) (defect : (I → Bool) → ℕ)
    (hconst : ∀ b : Bool, score (fun _ => b) ≤ 0)
    (hdescent : ∀ σ : I → Bool, (¬ ∃ b : Bool, σ = fun _ => b) →
      ∃ σ₁ σ₂ : I → Bool, 2*score σ ≤ score σ₁+score σ₂ ∧
        defect σ₁+defect σ₂ < 2*defect σ) :
    ∀ σ, score σ ≤ 0 := by
  classical
  obtain ⟨σmax,_,hmax⟩ := Finset.exists_max_image Finset.univ score (Finset.univ_nonempty)
  let tops := Finset.univ.filter (fun σ => score σ=score σmax)
  have ht : tops.Nonempty := ⟨σmax,by simp [tops]⟩
  obtain ⟨τ,hτ,hmin⟩ := Finset.exists_min_image tops defect ht
  have htmax : score τ=score σmax := (Finset.mem_filter.mp hτ).2
  have hτmax (σ : I → Bool) : score σ ≤ score τ := by
    rw [htmax]
    exact hmax σ (Finset.mem_univ _)
  have hc : ∃ b : Bool, τ=fun _ => b := by
    by_contra hn
    obtain ⟨σ₁,σ₂,hS,hD⟩ := hdescent τ hn
    have h₁ : score σ₁=score τ := by linarith [hτmax σ₁,hτmax σ₂]
    have h₂ : score σ₂=score τ := by linarith [hτmax σ₁,hτmax σ₂]
    have h₁t : σ₁∈tops := by simp only [tops,Finset.mem_filter,Finset.mem_univ,true_and,h₁,htmax]
    have h₂t : σ₂∈tops := by simp only [tops,Finset.mem_filter,Finset.mem_univ,true_and,h₂,htmax]
    have h₁d := hmin σ₁ h₁t
    have h₂d := hmin σ₂ h₂t
    omega
  obtain ⟨b,rfl⟩ := hc
  intro σ
  exact (hτmax σ).trans (hconst b)

def weighted (σ : I → Bool) (v : I → ℝ) : ℝ := ∑ x, if σ x then v x else 0

def halfWeighted (h σ : I → Bool) (v : I → ℝ) : ℝ :=
  ∑ x, if h x then (if σ x then v x else 0) else 0

theorem reflected_half (θ : I ≃ I) (hθ : Function.Involutive θ) (h : I → Bool)
    (hh : ∀ x, h (θ x) = !h x) (σ : I → Bool) (v : I → ℝ) :
    halfWeighted h σ (fun x => v (θ x)) = halfWeighted (fun x => !h x) (fun x => σ (θ x)) v := by
  have he := θ.sum_comp (fun x => if h x then (if σ x then v (θ x) else (0:ℝ)) else 0)
  change (∑ x, if h x then (if σ x then v (θ x) else (0:ℝ)) else 0) = _
  rw [← he]
  unfold halfWeighted
  apply Finset.sum_congr rfl
  intro x _
  rw [hh,hθ x]

theorem weighted_decomp (θ : I ≃ I) (hθ : Function.Involutive θ) (h : I → Bool)
    (hh : ∀ x, h (θ x) = !h x) (σ : I → Bool) (v : I → ℝ) :
    weighted σ v = halfWeighted h σ v + halfWeighted h (fun x => σ (θ x)) (fun x => v (θ x)) := by
  rw [reflected_half θ hθ h hh]
  have he : (fun x => σ (θ (θ x)))=σ := funext (fun x => congrArg σ (hθ x))
  rw [he]
  unfold weighted halfWeighted
  rw [← sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  cases hx : h x <;> simp [hx]

theorem weighted_fold_true (θ : I ≃ I) (hθ : Function.Involutive θ) (h : I → Bool)
    (hh : ∀ x, h (θ x) = !h x) (σ : I → Bool) (v : I → ℝ) :
    weighted (fold θ h true σ) v = halfWeighted h σ v + halfWeighted h σ (fun x => v (θ x)) := by
  rw [reflected_half θ hθ h hh]
  unfold weighted halfWeighted
  rw [← sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  cases hx : h x <;> simp [fold,hx]

theorem fold_false_eq_true_reflected (θ : I ≃ I) (hθ : Function.Involutive θ)
    (h : I → Bool) (σ : I → Bool) :
    fold θ h false σ = fold θ h true (fun x => σ (θ x)) := by
  funext x
  cases hx : h x <;> simp [fold,hx,hθ x]

@[simp] theorem weighted_false (v : I → ℝ) : weighted (fun _ => false) v=0 := by simp [weighted]
@[simp] theorem weighted_true (v : I → ℝ) : weighted (fun _ => true) v=∑ x,v x := by simp [weighted]

@[simp] theorem weighted_single (v : I → ℝ) (x : I) : weighted (fun y => decide (y=x)) v=v x := by
  simp [weighted]

section Torus
open Mettapedia.QuantumTheory.YangMills.WilsonReflectionPositivity.Lattice
variable {d n : ℕ}

/-- On the even torus, reflection Cauchy--Schwarz forces the maximum binary
pattern score to occur at a constant pattern. -/
theorem torus_bound (score : (Site d n → Bool) → ℝ)
    (hconst : ∀ b, score (fun _ => b) ≤ 0)
    (hfold : ∀ (axis : Fin (d+1)) (a : ZMod (2*n+1+3)) (σ : Site d n → Bool),
      2*score σ ≤ score (fold (Cell.reflection axis a) (Cell.half axis a) true σ) +
        score (fold (Cell.reflection axis a) (Cell.half axis a) false σ)) :
    ∀ σ, score σ ≤ 0 := by
  apply bound_of_reflection_descent score (disagreement Cell.Adjacent) hconst
  intro σ hσ
  obtain ⟨x,axis,hs⟩ := Cell.exists_step_disagreement σ hσ
  let a := x axis+1
  refine ⟨fold (Cell.reflection axis a) (Cell.half axis a) true σ,
    fold (Cell.reflection axis a) (Cell.half axis a) false σ,hfold axis a σ,?_⟩
  exact disagreement_fold_descent Cell.Adjacent (Cell.reflection axis a)
    (Cell.reflect_involutive axis a) (Cell.half axis a) (Cell.half_reflect axis a)
    (Cell.adjacent_reflect axis a) (Cell.crossed_neighbors axis a) σ
    ⟨x,x+StrongCouplingCrossing.step axis,⟨axis,Or.inl rfl⟩,Cell.step_crosses x axis,hs⟩

/-- Number of occupied source cells, expressed as a real sum. -/
def mass {I : Type*} [Fintype I] (σ : I → Bool) : ℝ := ∑ x, if σ x then 1 else 0

@[simp] theorem mass_const {I : Type*} [Fintype I] (b : Bool) :
    mass (fun _ : I => b) = if b then Fintype.card I else 0 := by cases b <;> simp [mass]

theorem mass_fold {I : Type*} [Fintype I] (θ : I ≃ I) (h : I → Bool) (σ : I → Bool) :
    mass (fold θ h true σ) + mass (fold θ h false σ) = 2*mass σ := by
  have hp (x : I) : (if fold θ h true σ x then (1:ℝ) else 0) +
      (if fold θ h false σ x then (1:ℝ) else 0) =
      (if σ x then (1:ℝ) else 0) + (if σ (θ x) then (1:ℝ) else 0) := by
    cases hx : h x <;> simp [fold,hx,add_comm]
  simp only [mass,← sum_add_distrib,hp]
  rw [sum_add_distrib,θ.sum_comp (fun x => if σ x then (1:ℝ) else 0)]
  ring

/-- The finite-volume chessboard inequality for a positive binary-source
partition function. The reflection inequalities are unnormalized. -/
theorem log_source_le (Z : (Site d n → Bool) → ℝ) (hZ : ∀ σ, 0 < Z σ)
    (hfold : ∀ (axis : Fin (d+1)) (a : ZMod (2*n+1+3)) (σ : Site d n → Bool),
      Z σ ^ 2 ≤ Z (fold (Cell.reflection axis a) (Cell.half axis a) true σ) *
        Z (fold (Cell.reflection axis a) (Cell.half axis a) false σ))
    (σ : Site d n → Bool) :
    Real.log (Z σ)-Real.log (Z fun _ => false) ≤
      mass σ / Fintype.card (Site d n) *
        (Real.log (Z fun _ => true)-Real.log (Z fun _ => false)) := by
  have hc : (Fintype.card (Site d n) : ℝ) ≠ 0 := by positivity
  let score := fun τ => Real.log (Z τ)-Real.log (Z fun _ => false) -
    mass τ / Fintype.card (Site d n) *
      (Real.log (Z fun _ => true)-Real.log (Z fun _ => false))
  have hconst (b : Bool) : score (fun _ => b) ≤ 0 := by
    cases b <;> simp only [score,mass_const,Bool.false_eq_true,ite_false,ite_true,Nat.cast_zero,zero_div,div_self hc,zero_mul,one_mul,sub_self,le_refl]
  have hs (axis : Fin (d+1)) (a : ZMod (2*n+1+3)) (τ : Site d n → Bool) :
      2*score τ ≤ score (fold (Cell.reflection axis a) (Cell.half axis a) true τ) +
        score (fold (Cell.reflection axis a) (Cell.half axis a) false τ) := by
    have hl := Real.log_le_log (sq_pos_of_pos (hZ τ)) (hfold axis a τ)
    rw [Real.log_pow,Real.log_mul (ne_of_gt (hZ _)) (ne_of_gt (hZ _))] at hl
    norm_num at hl
    have hm := mass_fold (Cell.reflection axis a) (Cell.half axis a) τ
    dsimp [score]
    have hm' := congrArg (fun u : ℝ => u / Fintype.card (Site d n) *
      (Real.log (Z fun _ => true)-Real.log (Z fun _ => false))) hm
    rw [add_div,add_mul,mul_div_assoc,mul_assoc] at hm'
    linarith
  have hh := torus_bound score hconst hs σ
  dsimp [score] at hh
  linarith

/-- A single insertion costs only a reciprocal-volume share of the
disseminated logarithmic partition ratio. -/
theorem log_single_source_le (Z : (Site d n → Bool) → ℝ) (hZ : ∀ σ, 0 < Z σ)
    (hfold : ∀ (axis : Fin (d+1)) (a : ZMod (2*n+1+3)) (σ : Site d n → Bool),
      Z σ ^ 2 ≤ Z (fold (Cell.reflection axis a) (Cell.half axis a) true σ) *
        Z (fold (Cell.reflection axis a) (Cell.half axis a) false σ)) (x : Site d n) :
    Real.log (Z (fun y => decide (y=x)))-Real.log (Z fun _ => false) ≤
      (Real.log (Z fun _ => true)-Real.log (Z fun _ => false)) / Fintype.card (Site d n) := by
  have h := log_source_le Z hZ hfold (fun y => decide (y=x))
  simpa [mass,div_eq_mul_inv,mul_comm] using h

end Torus

end Chessboard

namespace Lattice.Dissemination
open Chessboard
variable {d n : ℕ} {E : Type*} [Group E]
  [TopologicalSpace E] [IsTopologicalGroup E] [MeasurableSpace E] [BorelSpace E]
  [CompactSpace E] [SecondCountableTopology E]
variable (ν : Measure E) [IsProbabilityMeasure ν]

/-- Exact pinned Wilson partition with a binary family of reflected plaquette
sources. No other Wilson interaction is removed. -/
def sourcePartition (ψ : E → ℝ) (β t : ℝ) (p : Plaquette d n) (σ : Site d n → Bool) : ℝ :=
  ∫ U : Link d n → E, Real.exp (t*β*weighted σ (fun x =>
    plaquetteValue ψ (mark p x) (pin (skeleton d n) U))) * density ψ β (pin (skeleton d n) U)
      ∂Measure.pi (fun _ : Link d n => ν)

theorem integrable_sourcePartition {ψ : E → ℝ} (hψ : Continuous ψ) (β t : ℝ)
    (p : Plaquette d n) (σ : Site d n → Bool) :
    Integrable (fun U : Link d n → E => Real.exp (t*β*weighted σ (fun x =>
      plaquetteValue ψ (mark p x) (pin (skeleton d n) U))) * density ψ β (pin (skeleton d n) U))
        (Measure.pi fun _ : Link d n => ν) := by
  have hc : Continuous (fun U : Link d n → E => Real.exp (t*β*weighted σ (fun x =>
      plaquetteValue ψ (mark p x) (pin (skeleton d n) U))) * density ψ β (pin (skeleton d n) U)) := by
    have hs : Continuous (fun U : Link d n → E => weighted σ (fun x =>
        plaquetteValue ψ (mark p x) (pin (skeleton d n) U))) := by
      unfold weighted
      apply continuous_finsetSum
      intro x _
      split_ifs <;> first | exact continuous_const | (unfold plaquetteValue StrongCouplingTwist.holonomy; fun_prop)
    fun_prop
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem sourcePartition_pos {ψ : E → ℝ} (hψ : Continuous ψ) (β t : ℝ)
    (p : Plaquette d n) (σ : Site d n → Bool) : 0 < sourcePartition ν ψ β t p σ := by
  have hi := integrable_sourcePartition ν hψ β t p σ
  unfold sourcePartition
  simp only [density,← Real.exp_sum,← Real.exp_add] at hi ⊢
  exact integral_exp_pos hi

def halfMark (ψ : E → ℝ) (hψ : Continuous ψ) (β t : ℝ) (p : Plaquette d n)
    (e : Equiv.Perm (Fin (d+1))) (a : Site d n) (σ : Site d n → Bool) : C(Link d n → E,ℝ) :=
  ⟨fun U => Real.exp (t*β*halfWeighted (Cell.half (e 0) (a (e 0))) σ
    (fun x => plaquetteValue ψ (mark p x) U)),by
      refine Real.continuous_exp.comp (f := fun U => t*β*halfWeighted
        (Cell.half (e 0) (a (e 0))) σ (fun x => plaquetteValue ψ (mark p x) U)) ?_
      refine continuous_const.mul (g := fun U => halfWeighted
        (Cell.half (e 0) (a (e 0))) σ (fun x => plaquetteValue ψ (mark p x) U)) ?_
      unfold halfWeighted
      apply continuous_finsetSum
      intro x _
      split_ifs <;> first | exact continuous_const | (unfold plaquetteValue StrongCouplingTwist.holonomy; fun_prop)⟩

theorem halfMark_local (ψ : E → ℝ) (hψ : Continuous ψ) (β t : ℝ) (p : Plaquette d n)
    (e : Equiv.Perm (Fin (d+1))) (a : Site d n) (σ : Site d n → Bool) :
    HalfLocal (Frame.pullMark e a (halfMark ψ hψ β t p e a σ)) := by
  intro U V hUV
  have he : halfWeighted (Cell.half (e 0) (a (e 0))) σ
      (fun x => plaquetteValue ψ (mark p x) (Frame.inverseField e a U)) =
      halfWeighted (Cell.half (e 0) (a (e 0))) σ
      (fun x => plaquetteValue ψ (mark p x) (Frame.inverseField e a V)) := by
    unfold halfWeighted
    apply Finset.sum_congr rfl
    intro x _
    cases hx : Cell.half (e 0) (a (e 0)) x
    · simp [hx]
    · simp only [hx,ite_true]
      cases hs : σ x
      · simp
      · simp only [ite_true]
        exact halfLocal_value p e a ψ x hx U V hUV
  change Real.exp (t*β*_) = Real.exp (t*β*_)
  rw [he]

theorem sourcePartition_eq_form {ψ : E → ℝ} (hψ : Continuous ψ)
    (hclass : ∀ g h, ψ (g*h*g⁻¹)=ψ h) (hinv : ∀ g, ψ g⁻¹=ψ g)
    (β t : ℝ) (p : Plaquette d n) (e : Equiv.Perm (Fin (d+1))) (a : Site d n)
    (σ : Site d n → Bool) :
    sourcePartition ν ψ β t p σ = Frame.affineForm ν e a ψ β
      (halfMark ψ hψ β t p e a (fun x => σ (Cell.reflect (e 0) (a (e 0)) x)))
      (halfMark ψ hψ β t p e a σ) := by
  unfold sourcePartition Frame.affineForm
  apply integral_congr_ae
  filter_upwards [] with U
  simp only [halfMark,ContinuousMap.coe_mk,value_reflect p e a ψ hclass hinv]
  have h := weighted_decomp (Cell.reflection (e 0) (a (e 0)))
    (Cell.reflect_involutive (e 0) (a (e 0))) (Cell.half (e 0) (a (e 0)))
    (Cell.half_reflect (e 0) (a (e 0))) σ
    (fun x => plaquetteValue ψ (mark p x) (pin (skeleton d n) U))
  rw [h,← Real.exp_add]
  dsimp only [Cell.reflection,Equiv.coe_fn_mk]
  congr 1
  congr 1
  ring

theorem sourcePartition_fold_true {ψ : E → ℝ} (hψ : Continuous ψ)
    (hclass : ∀ g h, ψ (g*h*g⁻¹)=ψ h) (hinv : ∀ g, ψ g⁻¹=ψ g)
    (β t : ℝ) (p : Plaquette d n) (e : Equiv.Perm (Fin (d+1))) (a : Site d n)
    (σ : Site d n → Bool) :
    sourcePartition ν ψ β t p
      (fold (Cell.reflection (e 0) (a (e 0))) (Cell.half (e 0) (a (e 0))) true σ) =
      Frame.affineForm ν e a ψ β (halfMark ψ hψ β t p e a σ) (halfMark ψ hψ β t p e a σ) := by
  unfold sourcePartition Frame.affineForm
  apply integral_congr_ae
  filter_upwards [] with U
  simp only [halfMark,ContinuousMap.coe_mk,value_reflect p e a ψ hclass hinv]
  have h := weighted_fold_true (Cell.reflection (e 0) (a (e 0)))
    (Cell.reflect_involutive (e 0) (a (e 0))) (Cell.half (e 0) (a (e 0)))
    (Cell.half_reflect (e 0) (a (e 0))) σ
    (fun x => plaquetteValue ψ (mark p x) (pin (skeleton d n) U))
  rw [h,← Real.exp_add]
  dsimp only [Cell.reflection,Equiv.coe_fn_mk]
  congr 1
  congr 1
  ring

/-- The full pinned Wilson source satisfies the reflection inequalities used
in binary chessboard dissemination. -/
theorem sourcePartition_fold (hν : ν.map Inv.inv=ν) {ψ : E → ℝ} (hψ : Continuous ψ)
    (hclass : ∀ g h, ψ (g*h*g⁻¹)=ψ h) (hinv : ∀ g, ψ g⁻¹=ψ g)
    (β t : ℝ) (p : Plaquette d n) (axis : Fin (d+1)) (z : ZMod (2*n+1+3))
    (σ : Site d n → Bool) :
    sourcePartition ν ψ β t p σ ^ 2 ≤
      sourcePartition ν ψ β t p (fold (Cell.reflection axis z) (Cell.half axis z) true σ) *
      sourcePartition ν ψ β t p (fold (Cell.reflection axis z) (Cell.half axis z) false σ) := by
  let e : Equiv.Perm (Fin (d+1)) := Equiv.swap 0 axis
  let a : Site d n := Pi.single axis z
  let σ' := fun x => σ (Cell.reflect (e 0) (a (e 0)) x)
  have h := Frame.affineForm_sq_le ν hν e a hψ hclass hinv β
    (halfMark ψ hψ β t p e a σ') (halfMark ψ hψ β t p e a σ)
    (halfMark_local ψ hψ β t p e a σ') (halfMark_local ψ hψ β t p e a σ)
  rw [← sourcePartition_eq_form ν hψ hclass hinv β t p e a σ,
    ← sourcePartition_fold_true ν hψ hclass hinv β t p e a σ',
    ← sourcePartition_fold_true ν hψ hclass hinv β t p e a σ] at h
  have he := fold_false_eq_true_reflected (Cell.reflection (e 0) (a (e 0)))
    (Cell.reflect_involutive (e 0) (a (e 0))) (Cell.half (e 0) (a (e 0))) σ
  change fold _ _ false σ=fold _ _ true σ' at he
  rw [← he] at h
  simpa [e,a,mul_comm] using h

@[simp] theorem sourcePartition_false (ψ : E → ℝ) (β t : ℝ) (p : Plaquette d n) :
    sourcePartition ν ψ β t p (fun _ => false) =
      ∫ U : Link d n → E,density ψ β (pin (skeleton d n) U) ∂Measure.pi (fun _ : Link d n => ν) := by
  simp only [sourcePartition,weighted_false,mul_zero,Real.exp_zero,one_mul]

@[simp] theorem sourcePartition_single (ψ : E → ℝ) (β t : ℝ) (p : Plaquette d n) :
    sourcePartition ν ψ β t p (fun x => decide (x=p.1)) =
      ∫ U : Link d n → E,Real.exp (t*β*plaquetteValue ψ p (pin (skeleton d n) U))*
        density ψ β (pin (skeleton d n) U) ∂Measure.pi (fun _ : Link d n => ν) := by
  simp [sourcePartition,Chessboard.weighted,mark_base]

/-- The dissemination multiplicity is paid before the action is weakened. -/
theorem sourcePartition_true_le_half {ψ : E → ℝ} (hψ : Continuous ψ)
    (hn : ∀ g, 0≤ψ g) {β t : ℝ} (hβ : 0≤β) (ht : 0≤t)
    (hsmall : t*(2:ℝ)^(d+1)≤1/2) (p : Plaquette d n) :
    sourcePartition ν ψ β t p (fun _ => true) ≤
      sourcePartition ν ψ (β/2) t p (fun _ => false) := by
  have hi := integrable_sourcePartition ν hψ β t p (fun _ => true)
  have hj := integrable_sourcePartition ν hψ (β/2) t p (fun _ => false)
  unfold sourcePartition at *
  simp only [weighted_true,weighted_false,mul_zero,Real.exp_zero,one_mul] at hi hj ⊢
  apply integral_mono hi hj
  intro U
  have hs := sum_mark_le p ψ hn (pin (skeleton d n) U)
  have hS : 0≤∑ q : Plaquette d n,plaquetteValue ψ q (pin (skeleton d n) U) :=
    Finset.sum_nonneg (fun q _ => hn _)
  have hp := mul_le_mul_of_nonneg_left hs (mul_nonneg ht hβ)
  have hq := mul_le_mul_of_nonneg_right hsmall (mul_nonneg hβ hS)
  simp only [density,← Real.exp_sum,← Real.exp_add,← Finset.mul_sum]
  apply Real.exp_le_exp.mpr
  nlinarith

/-- Arbitrary finite binary source patterns retain a cost per selected cell. -/
theorem log_pattern_source_le_half (hν : ν.map Inv.inv=ν) {ψ : E → ℝ} (hψ : Continuous ψ)
    (hclass : ∀ g h, ψ (g*h*g⁻¹)=ψ h) (hinv : ∀ g, ψ g⁻¹=ψ g) (hn : ∀ g, 0≤ψ g)
    {β t : ℝ} (hβ : 0≤β) (ht : 0≤t) (hsmall : t*(2:ℝ)^(d+1)≤1/2)
    (p : Plaquette d n) (σ : Site d n → Bool) :
    Real.log (sourcePartition ν ψ β t p σ) -
      Real.log (sourcePartition ν ψ β t p (fun _ => false)) ≤
      mass σ / Fintype.card (Site d n) *
        (Real.log (sourcePartition ν ψ (β/2) t p (fun _ => false)) -
          Real.log (sourcePartition ν ψ β t p (fun _ => false))) := by
  have h := Chessboard.log_source_le (sourcePartition ν ψ β t p)
    (sourcePartition_pos ν hψ β t p) (sourcePartition_fold ν hν hψ hclass hinv β t p) σ
  have hh := Real.log_le_log (sourcePartition_pos ν hψ β t p (fun _ => true))
    (sourcePartition_true_le_half ν hψ hn hβ ht hsmall p)
  apply h.trans
  apply mul_le_mul_of_nonneg_left (sub_le_sub_right hh _)
  exact div_nonneg (by unfold mass; positivity) (by positivity)

/-- A single local source is controlled by a reciprocal-volume share of an
explicit global partition ratio, in the actual pinned Wilson measure. -/
theorem log_single_source_le_half (hν : ν.map Inv.inv=ν) {ψ : E → ℝ} (hψ : Continuous ψ)
    (hclass : ∀ g h, ψ (g*h*g⁻¹)=ψ h) (hinv : ∀ g, ψ g⁻¹=ψ g) (hn : ∀ g, 0≤ψ g)
    {β t : ℝ} (hβ : 0≤β) (ht : 0≤t) (hsmall : t*(2:ℝ)^(d+1)≤1/2) (p : Plaquette d n) :
    Real.log (sourcePartition ν ψ β t p (fun x => decide (x=p.1))) -
      Real.log (sourcePartition ν ψ β t p (fun _ => false)) ≤
      (Real.log (sourcePartition ν ψ (β/2) t p (fun _ => false)) -
        Real.log (sourcePartition ν ψ β t p (fun _ => false))) / Fintype.card (Site d n) := by
  have h := Chessboard.log_single_source_le (sourcePartition ν ψ β t p)
    (sourcePartition_pos ν hψ β t p) (sourcePartition_fold ν hν hψ hclass hinv β t p) p.1
  have hh := Real.log_le_log (sourcePartition_pos ν hψ β t p (fun _ => true))
    (sourcePartition_true_le_half ν hψ hn hβ ht hsmall p)
  exact h.trans (div_le_div_of_nonneg_right (sub_le_sub_right hh _) (by positivity))

theorem single_source_ratio_le (hν : ν.map Inv.inv=ν) {ψ : E → ℝ} (hψ : Continuous ψ)
    (hclass : ∀ g h, ψ (g*h*g⁻¹)=ψ h) (hinv : ∀ g, ψ g⁻¹=ψ g) (hn : ∀ g, 0≤ψ g)
    {β t : ℝ} (hβ : 0≤β) (ht : 0≤t) (hsmall : t*(2:ℝ)^(d+1)≤1/2) (p : Plaquette d n) :
    sourcePartition ν ψ β t p (fun x => decide (x=p.1)) /
      sourcePartition ν ψ β t p (fun _ => false) ≤
      Real.exp ((Real.log (sourcePartition ν ψ (β/2) t p (fun _ => false)) -
        Real.log (sourcePartition ν ψ β t p (fun _ => false))) / Fintype.card (Site d n)) := by
  apply (Real.log_le_iff_le_exp (div_pos
    (sourcePartition_pos ν hψ β t p _) (sourcePartition_pos ν hψ β t p _))).mp
  rw [Real.log_div (ne_of_gt (sourcePartition_pos ν hψ β t p _))
    (ne_of_gt (sourcePartition_pos ν hψ β t p _))]
  exact log_single_source_le_half ν hν hψ hclass hinv hn hβ ht hsmall p

end Lattice.Dissemination

#print axioms integral_conditional_square
#print axioms Lattice.closedHalf_iff
#print axioms Lattice.measurePreserving_theta
#print axioms Lattice.measurePreserving_join
#print axioms Lattice.plaquetteValue_theta
#print axioms Lattice.density_factorization
#print axioms Lattice.wilson_conditional_square
#print axioms Lattice.wilson_reflection_positive
#print axioms Lattice.partition_pos
#print axioms Lattice.bounded_wilson_reflection_positive
#print axioms Lattice.wilsonExpectation_reflection_positive

end Mettapedia.QuantumTheory.YangMills.WilsonReflectionPositivity


noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
open MeasureTheory Finset
open scoped Classical BigOperators

/-! Full Wilson sources retain every link variable and every Wilson interaction. -/
namespace Mettapedia.QuantumTheory.YangMills.WilsonReflectionPositivity.Lattice
namespace Frame
variable {d n : ℕ} {E : Type*} [Group E]
  [TopologicalSpace E] [IsTopologicalGroup E] [MeasurableSpace E] [BorelSpace E]
  [CompactSpace E] [SecondCountableTopology E]

def fullAffineForm (ν : Measure E) (e : Equiv.Perm (Fin (d+1))) (a : Site d n)
    (ψ : E → ℝ) (β : ℝ) (F G : C(Link d n → E,ℝ)) : ℝ :=
  ∫U,F (affineTheta e a U)*G U*density ψ β U ∂Measure.pi (fun _ : Link d n => ν)

lemma fullAffineForm_eq (ν : Measure E) [IsProbabilityMeasure ν]
    (e : Equiv.Perm (Fin (d+1))) (a : Site d n) {ψ : E → ℝ} (hψ : Continuous ψ)
    (hinv : ∀g,ψ g⁻¹=ψ g) (β : ℝ) (F G : C(Link d n → E,ℝ)) :
    fullAffineForm ν e a ψ β F G=pinnedForm ν ∅ ψ β (pullMark e a F) (pullMark e a G) := by
  have hc : Continuous (fun U : Link d n → E => F (affineTheta e a U)*G U*density ψ β U) := by fun_prop
  have hm:=measurePreserving_inverseField (d:=d) (n:=n) ν e a
  have he:=integral_map_of_stronglyMeasurable (μ:=Measure.pi fun _ : Link d n => ν)
    hm.measurable hc.stronglyMeasurable
  rw [hm.map_eq] at he
  unfold fullAffineForm
  rw [he]
  simp only [affineTheta_inverseField,density_inverseField e a ψ hinv β]
  have hp (U : Link d n → E) : pin ∅ U=U := by funext l;simp [pin]
  simp only [pinnedForm,pullMark,ContinuousMap.coe_mk,hp]

lemma fullAffineForm_sq_le (ν : Measure E) [IsProbabilityMeasure ν] (hν : ν.map Inv.inv=ν)
    (e : Equiv.Perm (Fin (d+1))) (a : Site d n) {ψ : E → ℝ} (hψ : Continuous ψ)
    (hclass : ∀g h,ψ (g*h*g⁻¹)=ψ h) (hinv : ∀g,ψ g⁻¹=ψ g) (β : ℝ)
    (F G : C(Link d n → E,ℝ))
    (hF : HalfLocal (pullMark e a F)) (hG : HalfLocal (pullMark e a G)) :
    fullAffineForm ν e a ψ β F G^2≤fullAffineForm ν e a ψ β F F*fullAffineForm ν e a ψ β G G := by
  simp only [fullAffineForm_eq ν e a hψ hinv β]
  exact pinnedForm_sq_le ν hν ∅ (by simp) hψ β hclass hinv (pullMark e a F) (pullMark e a G) hF hG
end Frame
namespace Dissemination.Full
open Chessboard
variable {d n : ℕ} {E : Type*} [Group E]
  [TopologicalSpace E] [IsTopologicalGroup E] [MeasurableSpace E] [BorelSpace E]
  [CompactSpace E] [SecondCountableTopology E]
variable (ν : Measure E) [IsProbabilityMeasure ν]
def sourcePartition (ψ : E → ℝ) (β t : ℝ) (p : Plaquette d n) (σ : Site d n → Bool) : ℝ :=
  ∫ U : Link d n → E, Real.exp (t*β*weighted σ (fun x =>
    plaquetteValue ψ (mark p x) U)) * density ψ β U
      ∂Measure.pi (fun _ : Link d n => ν)

theorem integrable_sourcePartition {ψ : E → ℝ} (hψ : Continuous ψ) (β t : ℝ)
    (p : Plaquette d n) (σ : Site d n → Bool) :
    Integrable (fun U : Link d n → E => Real.exp (t*β*weighted σ (fun x =>
      plaquetteValue ψ (mark p x) U)) * density ψ β U)
        (Measure.pi fun _ : Link d n => ν) := by
  have hc : Continuous (fun U : Link d n → E => Real.exp (t*β*weighted σ (fun x =>
      plaquetteValue ψ (mark p x) U)) * density ψ β U) := by
    have hs : Continuous (fun U : Link d n → E => weighted σ (fun x =>
        plaquetteValue ψ (mark p x) U)) := by
      unfold weighted
      apply continuous_finsetSum
      intro x _
      split_ifs <;> first | exact continuous_const | (unfold plaquetteValue StrongCouplingTwist.holonomy; fun_prop)
    fun_prop
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem sourcePartition_pos {ψ : E → ℝ} (hψ : Continuous ψ) (β t : ℝ)
    (p : Plaquette d n) (σ : Site d n → Bool) : 0 < sourcePartition ν ψ β t p σ := by
  have hi := integrable_sourcePartition ν hψ β t p σ
  unfold sourcePartition
  simp only [density,← Real.exp_sum,← Real.exp_add] at hi ⊢
  exact integral_exp_pos hi

omit [BorelSpace E] [CompactSpace E] [SecondCountableTopology E] [IsProbabilityMeasure ν] in
theorem sourcePartition_eq_form {ψ : E → ℝ} (hψ : Continuous ψ)
    (hclass : ∀ g h, ψ (g*h*g⁻¹)=ψ h) (hinv : ∀ g, ψ g⁻¹=ψ g)
    (β t : ℝ) (p : Plaquette d n) (e : Equiv.Perm (Fin (d+1))) (a : Site d n)
    (σ : Site d n → Bool) :
    sourcePartition ν ψ β t p σ = Frame.fullAffineForm ν e a ψ β
      (halfMark ψ hψ β t p e a (fun x => σ (Cell.reflect (e 0) (a (e 0)) x)))
      (halfMark ψ hψ β t p e a σ) := by
  unfold sourcePartition Frame.fullAffineForm
  apply integral_congr_ae
  filter_upwards [] with U
  simp only [halfMark,ContinuousMap.coe_mk,value_reflect p e a ψ hclass hinv]
  have h := weighted_decomp (Cell.reflection (e 0) (a (e 0)))
    (Cell.reflect_involutive (e 0) (a (e 0))) (Cell.half (e 0) (a (e 0)))
    (Cell.half_reflect (e 0) (a (e 0))) σ
    (fun x => plaquetteValue ψ (mark p x) U)
  rw [h,← Real.exp_add]
  dsimp only [Cell.reflection,Equiv.coe_fn_mk]
  congr 1
  congr 1
  ring

omit [BorelSpace E] [CompactSpace E] [SecondCountableTopology E] [IsProbabilityMeasure ν] in
theorem sourcePartition_fold_true {ψ : E → ℝ} (hψ : Continuous ψ)
    (hclass : ∀ g h, ψ (g*h*g⁻¹)=ψ h) (hinv : ∀ g, ψ g⁻¹=ψ g)
    (β t : ℝ) (p : Plaquette d n) (e : Equiv.Perm (Fin (d+1))) (a : Site d n)
    (σ : Site d n → Bool) :
    sourcePartition ν ψ β t p
      (fold (Cell.reflection (e 0) (a (e 0))) (Cell.half (e 0) (a (e 0))) true σ) =
      Frame.fullAffineForm ν e a ψ β (halfMark ψ hψ β t p e a σ) (halfMark ψ hψ β t p e a σ) := by
  unfold sourcePartition Frame.fullAffineForm
  apply integral_congr_ae
  filter_upwards [] with U
  simp only [halfMark,ContinuousMap.coe_mk,value_reflect p e a ψ hclass hinv]
  have h := weighted_fold_true (Cell.reflection (e 0) (a (e 0)))
    (Cell.reflect_involutive (e 0) (a (e 0))) (Cell.half (e 0) (a (e 0)))
    (Cell.half_reflect (e 0) (a (e 0))) σ
    (fun x => plaquetteValue ψ (mark p x) U)
  rw [h,← Real.exp_add]
  dsimp only [Cell.reflection,Equiv.coe_fn_mk]
  congr 1
  congr 1
  ring

/-- The full Wilson source satisfies the reflection inequalities used
in binary chessboard dissemination. -/
theorem sourcePartition_fold (hν : ν.map Inv.inv=ν) {ψ : E → ℝ} (hψ : Continuous ψ)
    (hclass : ∀ g h, ψ (g*h*g⁻¹)=ψ h) (hinv : ∀ g, ψ g⁻¹=ψ g)
    (β t : ℝ) (p : Plaquette d n) (axis : Fin (d+1)) (z : ZMod (2*n+1+3))
    (σ : Site d n → Bool) :
    sourcePartition ν ψ β t p σ ^ 2 ≤
      sourcePartition ν ψ β t p (fold (Cell.reflection axis z) (Cell.half axis z) true σ) *
      sourcePartition ν ψ β t p (fold (Cell.reflection axis z) (Cell.half axis z) false σ) := by
  let e : Equiv.Perm (Fin (d+1)) := Equiv.swap 0 axis
  let a : Site d n := Pi.single axis z
  let σ' := fun x => σ (Cell.reflect (e 0) (a (e 0)) x)
  have h := Frame.fullAffineForm_sq_le ν hν e a hψ hclass hinv β
    (halfMark ψ hψ β t p e a σ') (halfMark ψ hψ β t p e a σ)
    (halfMark_local ψ hψ β t p e a σ') (halfMark_local ψ hψ β t p e a σ)
  rw [← sourcePartition_eq_form ν hψ hclass hinv β t p e a σ,
    ← sourcePartition_fold_true ν hψ hclass hinv β t p e a σ',
    ← sourcePartition_fold_true ν hψ hclass hinv β t p e a σ] at h
  have he := fold_false_eq_true_reflected (Cell.reflection (e 0) (a (e 0)))
    (Cell.reflect_involutive (e 0) (a (e 0))) (Cell.half (e 0) (a (e 0))) σ
  change fold _ _ false σ=fold _ _ true σ' at he
  rw [← he] at h
  simpa [e,a,mul_comm] using h

omit [TopologicalSpace E] [IsTopologicalGroup E] [BorelSpace E] [CompactSpace E] [SecondCountableTopology E] [IsProbabilityMeasure ν] in
@[simp] theorem sourcePartition_false (ψ : E → ℝ) (β t : ℝ) (p : Plaquette d n) :
    sourcePartition ν ψ β t p (fun _ => false) =
      ∫ U : Link d n → E,density ψ β U ∂Measure.pi (fun _ : Link d n => ν) := by
  simp only [sourcePartition,weighted_false,mul_zero,Real.exp_zero,one_mul]

omit [TopologicalSpace E] [IsTopologicalGroup E] [BorelSpace E] [CompactSpace E] [SecondCountableTopology E] [IsProbabilityMeasure ν] in
@[simp] theorem sourcePartition_single (ψ : E → ℝ) (β t : ℝ) (p : Plaquette d n) :
    sourcePartition ν ψ β t p (fun x => decide (x=p.1)) =
      ∫ U : Link d n → E,Real.exp (t*β*plaquetteValue ψ p U)*
        density ψ β U ∂Measure.pi (fun _ : Link d n => ν) := by
  simp [sourcePartition,Chessboard.weighted,mark_base]

/-- The dissemination multiplicity is paid before the action is weakened. -/
theorem sourcePartition_true_le_half {ψ : E → ℝ} (hψ : Continuous ψ)
    (hn : ∀ g, 0≤ψ g) {β t : ℝ} (hβ : 0≤β) (ht : 0≤t)
    (hsmall : t*(2:ℝ)^(d+1)≤1/2) (p : Plaquette d n) :
    sourcePartition ν ψ β t p (fun _ => true) ≤
      sourcePartition ν ψ (β/2) t p (fun _ => false) := by
  have hi := integrable_sourcePartition ν hψ β t p (fun _ => true)
  have hj := integrable_sourcePartition ν hψ (β/2) t p (fun _ => false)
  unfold sourcePartition at *
  simp only [weighted_true,weighted_false,mul_zero,Real.exp_zero,one_mul] at hi hj ⊢
  apply integral_mono hi hj
  intro U
  have hs := sum_mark_le p ψ hn U
  have hS : 0≤∑ q : Plaquette d n,plaquetteValue ψ q U :=
    Finset.sum_nonneg (fun q _ => hn _)
  have hp := mul_le_mul_of_nonneg_left hs (mul_nonneg ht hβ)
  have hq := mul_le_mul_of_nonneg_right hsmall (mul_nonneg hβ hS)
  simp only [density,← Real.exp_sum,← Real.exp_add,← Finset.mul_sum]
  apply Real.exp_le_exp.mpr
  nlinarith

/-- Arbitrary finite binary source patterns retain a cost per selected cell. -/
theorem log_pattern_source_le_half (hν : ν.map Inv.inv=ν) {ψ : E → ℝ} (hψ : Continuous ψ)
    (hclass : ∀ g h, ψ (g*h*g⁻¹)=ψ h) (hinv : ∀ g, ψ g⁻¹=ψ g) (hn : ∀ g, 0≤ψ g)
    {β t : ℝ} (hβ : 0≤β) (ht : 0≤t) (hsmall : t*(2:ℝ)^(d+1)≤1/2)
    (p : Plaquette d n) (σ : Site d n → Bool) :
    Real.log (sourcePartition ν ψ β t p σ) -
      Real.log (sourcePartition ν ψ β t p (fun _ => false)) ≤
      mass σ / Fintype.card (Site d n) *
        (Real.log (sourcePartition ν ψ (β/2) t p (fun _ => false)) -
          Real.log (sourcePartition ν ψ β t p (fun _ => false))) := by
  have h := Chessboard.log_source_le (sourcePartition ν ψ β t p)
    (sourcePartition_pos ν hψ β t p) (sourcePartition_fold ν hν hψ hclass hinv β t p) σ
  have hh := Real.log_le_log (sourcePartition_pos ν hψ β t p (fun _ => true))
    (sourcePartition_true_le_half ν hψ hn hβ ht hsmall p)
  apply h.trans
  apply mul_le_mul_of_nonneg_left (sub_le_sub_right hh _)
  exact div_nonneg (by unfold mass; positivity) (by positivity)

/-- A single local source is controlled by a reciprocal-volume share of an
explicit global partition ratio, in the actual Wilson measure. -/
theorem log_single_source_le_half (hν : ν.map Inv.inv=ν) {ψ : E → ℝ} (hψ : Continuous ψ)
    (hclass : ∀ g h, ψ (g*h*g⁻¹)=ψ h) (hinv : ∀ g, ψ g⁻¹=ψ g) (hn : ∀ g, 0≤ψ g)
    {β t : ℝ} (hβ : 0≤β) (ht : 0≤t) (hsmall : t*(2:ℝ)^(d+1)≤1/2) (p : Plaquette d n) :
    Real.log (sourcePartition ν ψ β t p (fun x => decide (x=p.1))) -
      Real.log (sourcePartition ν ψ β t p (fun _ => false)) ≤
      (Real.log (sourcePartition ν ψ (β/2) t p (fun _ => false)) -
        Real.log (sourcePartition ν ψ β t p (fun _ => false))) / Fintype.card (Site d n) := by
  have h := Chessboard.log_single_source_le (sourcePartition ν ψ β t p)
    (sourcePartition_pos ν hψ β t p) (sourcePartition_fold ν hν hψ hclass hinv β t p) p.1
  have hh := Real.log_le_log (sourcePartition_pos ν hψ β t p (fun _ => true))
    (sourcePartition_true_le_half ν hψ hn hβ ht hsmall p)
  exact h.trans (div_le_div_of_nonneg_right (sub_le_sub_right hh _) (by positivity))

theorem single_source_ratio_le (hν : ν.map Inv.inv=ν) {ψ : E → ℝ} (hψ : Continuous ψ)
    (hclass : ∀ g h, ψ (g*h*g⁻¹)=ψ h) (hinv : ∀ g, ψ g⁻¹=ψ g) (hn : ∀ g, 0≤ψ g)
    {β t : ℝ} (hβ : 0≤β) (ht : 0≤t) (hsmall : t*(2:ℝ)^(d+1)≤1/2) (p : Plaquette d n) :
    sourcePartition ν ψ β t p (fun x => decide (x=p.1)) /
      sourcePartition ν ψ β t p (fun _ => false) ≤
      Real.exp ((Real.log (sourcePartition ν ψ (β/2) t p (fun _ => false)) -
        Real.log (sourcePartition ν ψ β t p (fun _ => false))) / Fintype.card (Site d n)) := by
  apply (Real.log_le_iff_le_exp (div_pos
    (sourcePartition_pos ν hψ β t p _) (sourcePartition_pos ν hψ β t p _))).mp
  rw [Real.log_div (ne_of_gt (sourcePartition_pos ν hψ β t p _))
    (ne_of_gt (sourcePartition_pos ν hψ β t p _))]
  exact log_single_source_le_half ν hν hψ hclass hinv hn hβ ht hsmall p


end Dissemination.Full
end Mettapedia.QuantumTheory.YangMills.WilsonReflectionPositivity.Lattice

end
