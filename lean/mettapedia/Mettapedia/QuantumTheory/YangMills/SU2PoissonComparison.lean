import Mettapedia.QuantumTheory.YangMills.SU2PoissonMarks
import Mettapedia.QuantumTheory.YangMills.TransferAuxiliary

/-!
# Comparing physical path integrals with transported auxiliary directions

A bond weight couples two physical slices to a separate bond variable.
Its integral in the latter need only be symmetric. The frames may use
both slices and the bond, with no symmetry under reversal. The constant
in the comparison uses the full period.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped Quaternion

namespace Mettapedia.QuantumTheory.YangMills.SU2Poisson

open CompactTransferGap.IntegralKernel
open SU2WilsonCoordinates

abbrev Frames (X G ι : Type*) := X → X → G → ι → Frame

variable {X G ι : Type*} [Fintype ι] {N : ℕ} [NeZero N] {s r : ℝ}

def augmented (E : X → X → G → ℝ) (s : ℝ) (D : Frames X G ι)
    (p : Bond X (Directions ι) G) : ℝ :=
  E p.1.1.1 p.1.2.1 p.2 * joint s (D p.1.1.1 p.1.2.1 p.2) p.1.1.2 p.1.2.2

def physical (E : X → X → G → ℝ) (b : ZMod N → Bool) (w : History N X G) : ℝ :=
  ∏ i, let p := orient (b i) (w.1 i) (w.1 (i+1))
       E p.1 p.2 (w.2 i)

def price (ι : Type*) [Fintype ι] (u : ℝ) := (1 / (1-u)^4)^Fintype.card ι

omit [NeZero N] in
theorem price_mono (h : s ≤ r) (hr : r < 1) :
    price ι s ≤ price ι r := by
  unfold price
  gcongr

theorem fixed_history (E : X → X → G → ℝ) (D : Frames X G ι) (hE : ∀ x y g, 0 ≤ E x y g)
    (hs : 0 ≤ s) (hs' : s < 1) (b : ZMod N → Bool) (w : History N X G) :
    (∫ v, scan (fun _ => augmented E s D) b w v) ≤
      physical E b w * price ι (s^N) := by
  let C (i : ZMod N) (j : ι) :=
    if b i then (D (w.1 (i+1)) (w.1 i) (w.2 i) j).symm
    else D (w.1 i) (w.1 (i+1)) (w.2 i) j
  have he (v) : scan (fun _ => augmented E s D) b w v =
      physical E b w * ∏ i, joint s (C i) (v i) (v (i+1)) := by
    rw [scan,physical,← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    cases hi : b i
    · simp only [C,hi,Bool.false_eq_true,ite_false]; rfl
    · simp only [C,hi,ite_true]
      exact congrArg (E (w.1 (i+1)) (w.1 i) (w.2 i) * ·) (joint_reverse _ s _ _)
  simp_rw [he,integral_const_mul]
  exact mul_le_mul_of_nonneg_left (cycle C hs hs') (Finset.prod_nonneg fun _ _ => hE _ _ _)

variable [MeasureSpace X] [MeasureSpace G]

omit [Fintype ι] in
def FrameMeasurable (D : Frames X G ι) : Prop :=
  ∀ j, Measurable (fun p : (X × X) × G × ℍ => D p.1.1 p.1.2 p.2.1 j p.2.2)

private theorem measurable_density (s : ℝ) :
    Measurable (fun p : ℍ × ℍ =>
      Mettapedia.Analysis.BallPoisson.density (s • p.1) p.2) := by
  unfold Mettapedia.Analysis.BallPoisson.density
  fun_prop

private theorem assemble_prod {S V H : Type*} [MeasurableSpace S] [MeasurableSpace V]
    [MeasurableSpace H] (q : V → H) (k : H × H → ℝ) (t : S → ι → H → H)
    (hq : Measurable q) (hk : Measurable k)
    (ht : ∀ i, Measurable (fun p : S × H => t p.1 i p.2)) :
    Measurable (fun p : S × (ι → V) × (ι → V) =>
      ∏ i, k (t p.1 i (q (p.2.1 i)),q (p.2.2 i))) := by
  apply Finset.measurable_prod
  intro i _
  have h : Measurable (fun z : ι → V => q (z i)) := hq.comp (measurable_pi_apply i)
  have hc : Measurable (fun p : S × (ι → V) × (ι → V) =>
      t p.1 i (q (p.2.1 i))) :=
    (ht i).comp (measurable_fst.prodMk (h.comp measurable_snd.fst))
  exact hk.comp (hc.prodMk (h.comp measurable_snd.snd))

theorem measurable_joint {S : Type*} [MeasurableSpace S] {f : S → ι → Frame}
    (hf : ∀ i, Measurable (fun p : S × ℍ => f p.1 i p.2)) :
    Measurable (fun p : S × (Directions ι × Directions ι) =>
      joint s (f p.1) p.2.1 p.2.2) :=
  assemble_prod quaternion _ (fun x i => f x i) continuous_quaternion.measurable
    (measurable_density s) hf

private theorem reorder {V : Type*} [MeasurableSpace V]
    {a : (X × X) × G → ℝ} {k : ((X × X) × G) × V × V → ℝ}
    (ha : Measurable a) (hk : Measurable k) :
    Measurable (fun p : Bond X V G =>
      a ((p.1.1.1,p.1.2.1),p.2) * k (((p.1.1.1,p.1.2.1),p.2),p.1.1.2,p.1.2.2)) := by
  fun_prop

theorem measurable_augmented {E : X → X → G → ℝ} {D : Frames X G ι}
    (hE : Measurable (fun p : (X × X) × G => E p.1.1 p.1.2 p.2)) (hD : FrameMeasurable D) :
    Measurable (augmented E s D) := by
  have hd : ∀ i, Measurable (fun p : ((X × X) × G) × ℍ => D p.1.1.1 p.1.1.2 p.1.2 i p.2) :=
    fun i => (hD i).comp (show Measurable (fun p : ((X × X) × G) × ℍ =>
      (p.1.1,p.1.2,p.2)) by fun_prop)
  exact reorder hE (measurable_joint (s := s) (f := fun p : (X × X) × G =>
    D p.1.1 p.1.2 p.2) hd)
omit [MeasureSpace X] [MeasureSpace G] in
theorem augmented_bound {E : X → X → G → ℝ} (D : Frames X G ι)
    (hE : ∀ x y g, |E x y g| ≤ 1) (hs : 0 ≤ s) (h : s ≤ r) (hr : r < 1)
    (p : Bond X (Directions ι) G) : |augmented E s D p| ≤ price ι r := by
  rw [augmented,abs_mul,abs_of_pos (joint_pos _ hs (h.trans_lt hr) _ _)]
  exact (mul_le_of_le_one_left (joint_pos _ hs (h.trans_lt hr) _ _).le (hE _ _ _)).trans
    ((joint_bound _ hs (h.trans_lt hr) _ _).trans (price_mono h hr))

omit [Fintype ι] in
theorem measurable_physical {E : X → X → G → ℝ}
    (hE : Measurable (fun p : (X × X) × G => E p.1.1 p.1.2 p.2)) (b : ZMod N → Bool) :
    Measurable (physical E b) := by
  unfold physical
  apply Finset.measurable_prod
  intro i _
  exact hE.comp (show Measurable (fun w : History N X G =>
    (orient (b i) (w.1 i) (w.1 (i+1)), w.2 i)) by
      cases b i <;> simp only [orient,Bool.false_eq_true,ite_true,ite_false] <;> fun_prop)

variable [IsProbabilityMeasure (volume : Measure X)] [IsProbabilityMeasure (volume : Measure G)]

omit [Fintype ι] in
theorem integrable_physical {E : X → X → G → ℝ}
    (hE : Measurable (fun p : (X × X) × G => E p.1.1 p.1.2 p.2))
    (hb : ∀ x y g, |E x y g| ≤ 1) (b : ZMod N → Bool) :
    Integrable (physical E b) volume := by
  refine integrable_bounded (measurable_physical hE b) (M := 1) fun w => ?_
  rw [physical,Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun _ _ => hb _ _ _

omit [Fintype ι] in
theorem integrated_physical {E : X → X → G → ℝ}
    (hE : Measurable (fun p : (X × X) × G => E p.1.1 p.1.2 p.2))
    (hb : ∀ x y g, |E x y g| ≤ 1)
    (hs : ∀ x y, (∫ g, E x y g) = ∫ g, E y x g) (b : ZMod N → Bool) :
    (∫ w, physical E b w) =
      ∫ x : ZMod N → X, ∏ i, ∫ g, E (x i) (x (i+1)) g := by
  refine (integral_prod _ (integrable_physical hE hb b)).trans ?_
  apply integral_congr_ae
  filter_upwards with x
  let k (i : ZMod N) := orient (b i) (x i) (x (i+1))
  refine (integral_fintype_prod_volume_eq_prod (E := fun _ : ZMod N => G)
    (fun i g => E (k i).1 (k i).2 g)).trans ?_
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold k
  cases b i
  · rfl
  · exact hs _ _

variable [TopologicalSpace X] [BorelSpace X] [CompactSpace X]
    [T2Space X] [SecondCountableTopology X]

theorem comparison (hN : Even N) {E : X → X → G → ℝ}
    (hE : Measurable (fun p : (X × X) × G => E p.1.1 p.1.2 p.2))
    (hp : ∀ x y g, 0 ≤ E x y g) (hb : ∀ x y g, |E x y g| ≤ 1)
    (hy : ∀ x y, (∫ g, E x y g) = ∫ g, E y x g)
    {D : ZMod N → Frames X G ι} (hD : ∀ i, FrameMeasurable (D i))
    {a : ZMod N → ℝ} (ha : ∀ i, 0 ≤ a i) (hu : ∀ i, a i ≤ r) (hr : r < 1)
    {f g : ZMod N → X × Directions ι → X × Directions ι}
    (hf : ∀ i, MeasurePreserving (f i) volume volume)
    (hg : ∀ i, MeasurePreserving (g i) volume volume) :
    (∫ w : History N X G, ∫ v,
      scan (fun t => changeBond (f t) (g t) (augmented E (a t) (D t))) (fun _ => false) w v) ≤
      (∫ x : ZMod N → X, ∏ i, ∫ z, E (x i) (x (i+1)) z) * price ι (r^N) := by
  have hh (t) := augmented_bound (D t) hb (ha t) (hu t) hr
  have hm (t) := measurable_augmented (s := a t) hE (hD t)
  have hc : 0 ≤ price ι r := by unfold price; positivity
  obtain ⟨i,hi⟩ := scan_changes hN hm hc hh hf hg
  refine hi.trans ?_
  rw [← integrated_physical hE hb hy (direction (N := N)), ← integral_mul_const]
  refine integral_mono (integrable_scan _ (fun _ => hm i) (fun _ => hh i))
    ((integrable_physical hE hb _).mul_const _) fun w => ?_
  refine (fixed_history E (D i) hp (ha i) ((hu i).trans_lt hr) direction w).trans ?_
  exact mul_le_mul_of_nonneg_left
    (price_mono (pow_le_pow_left₀ (ha i) (hu i) N)
      (pow_lt_one₀ ((ha i).trans (hu i)) hr (NeZero.ne N)))
    (Finset.prod_nonneg fun _ _ => hp _ _ _)

end Mettapedia.QuantumTheory.YangMills.SU2Poisson
