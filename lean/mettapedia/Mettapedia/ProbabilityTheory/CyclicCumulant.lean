import Mettapedia.ProbabilityTheory.CumulantResampling
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Connected correlations by cyclic copies

Use a distinguished reading on copy zero. For the other readings use
their first Fourier mode on the copies. All nonempty unmarked moments
of order strictly below the number of copies vanish. The resulting
marked moment is exactly the squarefree coefficient of the logarithmic
derivative. A cyclic change on only part of the readings makes that
contribution vanish.

This is the classical replica formula of Good in a form with a fixed
distinguished copy, as used in local replica cancellations.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Finset
namespace Mettapedia.ProbabilityTheory.CyclicCumulant
open CumulantResampling

variable {ι : Type*} [DecidableEq ι]

private lemma interchange (s : Finset ι) (f : Finset ι → Finset ι → ℂ) :
    (∑ u ∈ s.powerset, ∑ t ∈ (s \ u).powerset, f u t) =
       ∑ t ∈ s.powerset, ∑ u ∈ (s \ t).powerset, f u t := by
  have he (u : Finset ι) : (s \ u).powerset =
      s.powerset.filter (fun t => Disjoint t u) := by
    ext t
    simp [Finset.subset_sdiff]
  simp_rw [he, sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun t _ => sum_congr rfl fun u _ => by simp only [disjoint_comm (a := t)]

private lemma assemble {m : Finset ι → ℂ} (hm : m ∅ = 1) (a r : Finset ι → ℂ)
    (s : Finset ι) :
    (∑ u ∈ s.powerset, r u * a (s \ u)) =
      ∑ t ∈ s.powerset, coeff m a t *
        ∑ u ∈ (s \ t).powerset, r u * m ((s \ t) \ u) := by
  calc
    _ = ∑ u ∈ s.powerset, ∑ t ∈ (s \ u).powerset,
        r u * (coeff m a t * m ((s \ u) \ t)) := by
      simp_rw [← mul_sum, reconstruct hm]
    _ = _ := by
      rw [interchange]
      refine sum_congr rfl fun t _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun u _ => by rw [sdiff_sdiff, sdiff_sdiff, sup_comm, mul_left_comm]

variable {n : ℕ}

def phase (j : Fin (n+1)) : ℂ := ZMod.stdAddChar (ZMod.finEquiv _ j)

theorem phase_zero : phase (0 : Fin (n+1)) = 1 := by
  rw [phase, map_zero, AddChar.map_zero_eq_one]

theorem phase_add (i j : Fin (n+1)) : phase (i+j) = phase i * phase j := by
  simp only [phase, map_add, AddChar.map_add_eq_mul]

theorem phase_ne {k : ℕ} (hk : 0 < k) (hle : k ≤ n) :
    phase (1 : Fin (n+1)) ^ k ≠ 1 := by
  rw [phase, map_one, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one]
  intro h
  have he : (k : ZMod (n+1)) = 0 := ZMod.injective_stdAddChar (by
    rw [h, AddChar.map_zero_eq_one])
  exact (Nat.not_succ_le_self n) ((Nat.le_of_dvd hk
    ((ZMod.natCast_eq_zero_iff k (n+1)).mp he)).trans hle)

/-- A relabeling on a nonempty proper group of readings annihilates
its contribution, even after multiplication by an invariant weight. -/
theorem cancel {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (τ : Ω ≃ᵐ Ω) (hτ : MeasurePreserving τ μ μ)
    (F : Ω → ℂ) {k : ℕ} (hk : 0 < k) (hle : k ≤ n)
    (hF : ∀ x, F (τ x) = phase (1 : Fin (n+1)) ^ k * F x) :
    (∫ x, F x ∂μ) = 0 := by
  have he := hτ.integral_comp' F
  simp_rw [hF] at he
  rw [integral_const_mul] at he
  by_contra hn
  exact phase_ne hk hle ((mul_eq_right₀ hn).mp he)

variable {X : Type*}

def mode (f : X → ℂ) (z : Fin (n+1) → X) : ℂ := ∑ j, phase j * f (z j)

variable [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

def copies (n : ℕ) := Measure.pi (fun _ : Fin (n+1) => μ)

instance (n : ℕ) : IsProbabilityMeasure (copies μ n) := by
  unfold copies
  infer_instance

def rotation (n : ℕ) (X : Type*) [MeasurableSpace X] :=
  MeasurableEquiv.piCongrLeft (fun _ : Fin (n+1) => X) (Equiv.addRight 1)

theorem mode_rotation (f : X → ℂ) (z : Fin (n+1) → X) :
    mode f (rotation n X z) = phase (1 : Fin (n+1)) * mode f z := by
  rw [mode, ← Equiv.sum_comp (Equiv.addRight (1 : Fin (n+1))), mode, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [rotation, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  simp only [Equiv.coe_addRight, phase_add]
  ring

omit [DecidableEq ι] in
theorem mode_vanish (f : ι → X → ℂ) {s : Finset ι}
    (hs : s.Nonempty) (hle : s.card ≤ n) :
    (∫ z, ∏ i ∈ s, mode (f i) z ∂copies μ n) = 0 := by
  refine cancel (rotation n X) (measurePreserving_piCongrLeft
    (fun _ : Fin (n+1) => μ) _) _ (card_pos.mpr hs) hle ?_
  intro z
  simp only [mode_rotation, prod_mul_distrib, prod_const]

def rest (f : X → ℂ) (z : Fin n → X) : ℂ :=
  ∑ j : Fin n, phase ((0 : Fin (n+1)).succAbove j) * f (z j)

theorem split_mode (f : X → ℂ) (p : X × (Fin n → X)) :
    mode f ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => X) 0).symm p) =
      rest f p.2 + f p.1 := by
  rw [mode, Fin.sum_univ_succAbove _ 0, MeasurableEquiv.piFinSuccAbove_symm_apply]
  simp only [Fin.insertNthEquiv_apply, Fin.insertNth_apply_same,
    Fin.insertNth_apply_succAbove, phase_zero, one_mul, rest, add_comm]

def base (f : ι → X → ℂ) (g : X → ℂ) (t : Finset ι) :=
  ∫ x, g x * ∏ i ∈ t, f i x ∂μ

def auxiliary (n : ℕ) (f : ι → X → ℂ) (t : Finset ι) :=
  ∫ z, ∏ i ∈ t, rest (f i) z ∂Measure.pi (fun _ : Fin n => μ)

variable (f : ι → X → ℂ) {B : ℝ} (hf : ∀ i, Measurable (f i)) (bf : ∀ i x, ‖f i x‖ ≤ B)
  (g : X → ℂ) (hg : Measurable g) (bg : ∀ x, ‖g x‖ ≤ B)

theorem norm_phase (j : Fin (n+1)) : ‖phase j‖ = 1 := by
  simp [phase, ZMod.stdAddChar_apply, Circle.norm_coe]

include hf bf hg bg in
theorem split_integral (n : ℕ) (s : Finset ι) :
    (∫ z, g (z 0) * ∏ i ∈ s, mode (f i) z ∂copies μ n) =
      ∑ u ∈ s.powerset, auxiliary μ n f u * base μ f g (s \ u) := by
  let ν := Measure.pi (fun _ : Fin n => μ)
  let L (u : Finset ι) (x : X) := g x * ∏ i ∈ s \ u, f i x
  let R (u : Finset ι) (z : Fin n → X) := ∏ i ∈ u, rest (f i) z
  have hh (p : X × (Fin n → X)) :
      g (((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => X) 0).symm p) 0) *
          (∏ i ∈ s, mode (f i)
            ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => X) 0).symm p)) =
        ∑ u ∈ s.powerset, L u p.1 * R u p.2 := by
    simp_rw [split_mode]
    rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
      Fin.insertNth_apply_same, prod_add, mul_sum]
    exact sum_congr rfl fun u _ => by unfold L R; ring
  have hi (u) : Integrable (fun p : X × (Fin n → X) => L u p.1 * R u p.2) (μ.prod ν) := by
    have hr (i : ι) (z : Fin n → X) : ‖rest (f i) z‖ ≤ n * B := by
      exact (norm_sum_le ..).trans <| calc
        _ ≤ ∑ _j : Fin n, B := by
          refine sum_le_sum fun j _ => ?_
          rw [norm_mul, norm_phase, one_mul]
          exact bf _ _
        _ = _ := by simp
    refine Integrable.of_bound (C := B * B ^ (s \ u).card * (n * B) ^ u.card)
      (by unfold L R rest; exact Measurable.aestronglyMeasurable (by fun_prop)) ?_
    refine ae_of_all _ fun p => ?_
    unfold L R
    rw [norm_mul, norm_mul, norm_prod, norm_prod]
    have hn : 0 ≤ B := le_trans (norm_nonneg _) (bg p.1)
    gcongr
    · exact bg p.1
    · simpa only [prod_const] using prod_le_prod₀ (s := s \ u)
        (f := fun i => ‖f i p.1‖) (fun _ _ => norm_nonneg _) (fun i _ => bf i p.1)
    · simpa only [prod_const] using prod_le_prod₀ (s := u)
        (f := fun i => ‖rest (f i) p.2‖) (fun _ _ => norm_nonneg _) (fun i _ => hr i p.2)
  rw [copies, ← (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0).symm.integral_comp']
  simp_rw [hh]
  rw [integral_finsetSum _ (fun u _ => hi u)]
  refine sum_congr rfl fun u _ => ?_
  rw [integral_prod_mul, mul_comm]
  rfl

include hf bf hg bg in
/-- Good's formula with the distinguished reading kept on copy zero.
The number of copies may be any integer strictly above the number
of other readings. -/
theorem replica {s : Finset ι} (hle : s.card ≤ n) :
    coeff (base μ f (fun _ => 1)) (base μ f g) s =
      ∫ z, g (z 0) * ∏ i ∈ s, mode (f i) z ∂copies μ n := by
  let m := base μ f (fun _ => 1)
  have hm : m ∅ = 1 := by simp [m, base]
  have hu (t : Finset ι) :
      (∑ u ∈ t.powerset, auxiliary μ n f u * m (t \ u)) =
        ∫ z, ∏ i ∈ t, mode (f i) z ∂copies μ n := by
    have hh := split_integral μ f hf (B := max B 1)
      (fun i x => (bf i x).trans (le_max_left _ _)) (fun _ => 1) measurable_const
      (fun _ => by simp) n t
    simpa only [one_mul, m] using hh.symm
  rw [split_integral μ f hf bf g hg bg, assemble hm]
  simp_rw [hu]
  rw [sum_eq_single s]
  · simp [m]
  · intro t ht hn
    have hh : (s \ t).Nonempty := sdiff_nonempty.mpr fun h =>
      hn (Subset.antisymm (mem_powerset.mp ht) h)
    rw [mode_vanish μ f hh ((card_le_card sdiff_subset).trans hle), mul_zero]
  · exact fun h => (h (mem_powerset_self _)).elim

omit [DecidableEq ι] in
/-- Cancellation by a rotation on a single group of marks.
The second factor can be the indicator of an invariant event or
any invariant density. -/
theorem cancel_product {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    (τ : Ω ≃ᵐ Ω) (hτ : MeasurePreserving τ ν ν)
    (F : ι → Ω → ℂ) (w : Ω → ℂ) (hw : ∀ x, w (τ x) = w x)
    {t s : Finset ι} (ht : t ⊆ s) (hne : t.Nonempty) (hle : t.card ≤ n)
    (hin : ∀ i ∈ t, ∀ x, F i (τ x) = phase (1 : Fin (n+1)) * F i x)
    (hout : ∀ i ∈ s, i ∉ t → ∀ x, F i (τ x) = F i x) :
    (∫ x, w x * ∏ i ∈ s, F i x ∂ν) = 0 := by
  classical
  refine cancel τ hτ _ (card_pos.mpr hne) hle ?_
  intro x
  have split (G : ι → ℂ) : (∏ i ∈ t, G i) * (∏ i ∈ s \ t, G i) = ∏ i ∈ s, G i := by
    rw [mul_comm, prod_sdiff ht]
  have he : (∏ i ∈ s, F i (τ x)) =
      (∏ i ∈ t, phase (1 : Fin (n+1)) * F i x) * ∏ i ∈ s \ t, F i x := by
    rw [← split (fun i => F i (τ x))]
    exact congrArg₂ (· * ·) (prod_congr rfl fun i hi => hin i hi x)
      (prod_congr rfl fun i hi => hout i (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2 x)
  rw [hw, he, prod_mul_distrib, prod_const, mul_assoc, split, mul_left_comm]

/-- A configuration-dependent choice of the nontrivial phase is
allowed. It must remain unchanged by the same transformation. -/
theorem localize {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    (τ : Ω ≃ᵐ Ω) (hτ : MeasurePreserving τ ν ν)
    (F : Ω → ℂ) (hF : Integrable F ν) (k : Ω → Fin (n+1)) (hk : Measurable k)
    (hi : ∀ x, k (τ x) = k x)
    (he : ∀ x, k x ≠ 0 → F (τ x) = phase (1 : Fin (n+1)) ^ (k x).val * F x) :
    (∫ x, F x ∂ν) = ∫ x in {x | k x = 0}, F x ∂ν := by
  let L (a : Fin (n+1)) := {x | k x = a}
  have hm (a) : MeasurableSet (L a) := hk (measurableSet_singleton a)
  have hc : (∫ x, F x ∂ν) = ∑ a, ∫ x, (L a).indicator F x ∂ν := by
    rw [← integral_finsetSum _ (fun a _ => hF.indicator (hm a))]
    exact integral_congr_ae (ae_of_all _ fun x => by
      simp only [Set.indicator, L, Set.mem_ofPred, sum_ite_eq, mem_univ, ite_true])
  rw [hc, sum_eq_single (0 : Fin (n+1))]
  · rw [integral_indicator (hm _)]
  · intro j _ hj
    have hp : 0 < j.val := Nat.pos_of_ne_zero fun h => hj (Fin.ext h)
    refine cancel τ hτ _ hp (Nat.le_of_lt_succ j.isLt) ?_
    intro x
    by_cases h : k x = j
    · simp [Set.indicator, L, hi, h, he x (h.trans_ne hj)]
    · simp [Set.indicator, L, hi, h]
  · simp

omit [MeasurableSpace X] in
theorem norm_mode (f : X → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (z : Fin (n+1) → X) :
    ‖mode f z‖ ≤ (n+1 : ℝ) := by
  refine (norm_sum_le ..).trans ?_
  simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_add,
    Nat.cast_one] using sum_le_sum (s := univ) (f := fun j => ‖phase j * f (z j)‖)
    (g := fun _ => (1 : ℝ)) fun j _ => by rw [norm_mul, norm_phase, one_mul]; exact hf _

include hf hg in
/-- A coupling with extra randomness may supply the local symmetry.
The bound counts only configurations without a nontrivial rotation. -/
theorem norm_le_residual {s : Finset ι} (hs : s.card ≤ n)
    (hu : ∀ i x, ‖f i x‖ ≤ 1) (hv : ∀ x, ‖g x‖ ≤ 1)
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    (Z : Ω → Fin (n+1) → X) (hZ : MeasurePreserving Z ν (copies μ n))
    (τ : Ω ≃ᵐ Ω) (hτ : MeasurePreserving τ ν ν)
    (k : Ω → Fin (n+1)) (hk : Measurable k) (hi : ∀ x, k (τ x) = k x)
    (he : ∀ x, k x ≠ 0 →
      g (Z (τ x) 0) * (∏ i ∈ s, mode (f i) (Z (τ x))) =
      phase (1 : Fin (n+1)) ^ (k x).val * (g (Z x 0) * ∏ i ∈ s, mode (f i) (Z x))) :
    ‖coeff (base μ f (fun _ => 1)) (base μ f g) s‖ ≤
      (n+1 : ℝ)^s.card * ν.real {x | k x = 0} := by
  let F (z : Fin (n+1) → X) := g (z 0) * ∏ i ∈ s, mode (f i) z
  have hm : Measurable F := by unfold F mode; fun_prop
  have hb (x) : ‖F (Z x)‖ ≤ (n + 1 : ℝ)^s.card := by
    unfold F
    rw [norm_mul, norm_prod]
    refine (mul_le_of_le_one_left (by positivity) (hv _)).trans ?_
    simpa only [prod_const] using prod_le_prod₀ (s := s)
      (f := fun i => ‖mode (f i) (Z x)‖) (fun _ _ => norm_nonneg _)
      (fun i _ => norm_mode (f i) (hu i) (Z x))
  have hiF : Integrable (fun x => F (Z x)) ν :=
    Integrable.of_bound (hm.comp hZ.measurable).aestronglyMeasurable _ (ae_of_all _ hb)
  have heq := integral_map_of_stronglyMeasurable (μ := ν) hZ.measurable hm.stronglyMeasurable
  rw [hZ.map_eq] at heq
  rw [replica μ f hf hu g hg hv hs]
  change ‖∫ z, F z ∂copies μ n‖ ≤ _
  rw [heq, localize τ hτ _ hiF k hk hi he]
  exact norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) (fun x _ => hb x)

end Mettapedia.ProbabilityTheory.CyclicCumulant
