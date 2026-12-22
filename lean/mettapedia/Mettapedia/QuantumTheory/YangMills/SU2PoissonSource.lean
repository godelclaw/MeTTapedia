import Mettapedia.QuantumTheory.YangMills.SU2PoissonComparison

/-!
# A signed source inequality for transported observations

A comparison of physical weights before integration implies a Laplace
transform bound. The observation can depend on the complete physical
configuration, and transported directions start from product Haar.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped Quaternion

namespace Mettapedia.QuantumTheory.YangMills.SU2Poisson
open CompactTransferGap.IntegralKernel
open SU2WilsonCoordinates

variable {X G ι : Type*} [Fintype ι] {N : ℕ} [NeZero N] {r : ℝ}

def framesAt (D : ZMod N → Frames X G ι) (w : History N X G) (t : ZMod N) :=
  D t (w.1 t) (w.1 (t+1)) (w.2 t)

def observed (r : ℝ) (D : ZMod N → Frames X G ι)
    (L : History N X G → ZMod N → Signal ι) (w : History N X G) (x : Directions ι) :=
  ∑ t : ZMod N, r^t.val * L w t (shift (flow (framesAt D w) t.val) (point x))

variable [MeasureSpace X] [MeasureSpace G] {D : ZMod N → Frames X G ι}
    {L : History N X G → ZMod N → Signal ι}

omit [Fintype ι] [NeZero N] in
theorem measurable_flow (hD : ∀ i, FrameMeasurable (D i)) (n : ℕ) (j : ι) :
    Measurable (fun p : History N X G × ℍ => flow (framesAt D p.1) n j p.2) := by
  induction n with
  | zero => exact measurable_snd
  | succ n ih =>
    let t : ZMod N := (n : ZMod N)
    exact (hD t j).comp (show Measurable (fun p : History N X G × ℍ =>
      ((p.1.1 t,p.1.1 (t+1)),p.1.2 t,flow (framesAt D p.1) n j p.2)) by fun_prop)

theorem measurable_observed (hD : ∀ t, FrameMeasurable (D t))
    (hL : ∀ t, Measurable (fun p : History N X G × (ι → ℍ) => L p.1 t p.2)) :
    Measurable (Function.uncurry (observed r D L)) := by
  unfold Function.uncurry observed
  apply Finset.measurable_sum
  intro t _
  apply Measurable.const_mul
  have he : Measurable (fun p : History N X G × Directions ι =>
      shift (flow (framesAt D p.1) t.val) (point p.2)) := by
    refine measurable_pi_lambda _ fun j => ?_
    exact (measurable_flow hD t.val j).comp
      (measurable_fst.prodMk ((measurable_pi_apply j).comp
        (continuous_point.measurable.comp measurable_snd)))
  exact (hL t).comp (measurable_fst.prodMk he)

private theorem integrate_lower {K : ZMod N → Bond X (Directions ι) G → ℝ}
    {E : X → X → G → ℝ} {M C : ℝ} (hp : ∀ x y g, 0 ≤ E x y g)
    (hm : ∀ i, Measurable (K i)) (hb : ∀ i p, |K i p| ≤ M)
    (hr : 0 ≤ r) (hr' : r < 1)
    (h : ∀ w v, physical E (fun _ => false) w *
        (Real.exp (∑ i, L w i (point (v i))) *
          ∏ i, joint (cut r i) (framesAt D w i) (v i) (v (i+1))) ≤
        Real.exp C * scan K (fun _ => false) w v)
    (w : History N X G) :
    physical E (fun _ => false) w * (∫ x, Real.exp (observed r D L w x)) ≤
      Real.exp C * ∫ v, scan K (fun _ => false) w v := by
  refine (mul_le_mul_of_nonneg_left (open_lower (framesAt D w) hr hr' (L w))
    (show 0 ≤ physical E (fun _ => false) w from Finset.prod_nonneg fun _ _ => hp _ _ _)).trans ?_
  rw [← integral_const_mul,← integral_const_mul]
  have hs : Integrable (scan K (fun _ => false) w) volume :=
    integrable_bounded ((measurable_scan _ hm).comp (measurable_const.prodMk measurable_id))
      (scan_bound _ hb w)
  refine integral_mono_of_nonneg (ae_of_all _ fun v => ?_) (hs.const_mul _) (ae_of_all _ (h w))
  exact mul_nonneg (Finset.prod_nonneg fun _ _ => hp _ _ _)
    (mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun i _ =>
      (joint_pos _ (cut_nonneg hr i) (cut_lt hr' i) _ _).le))

variable [IsProbabilityMeasure (volume : Measure X)] [IsProbabilityMeasure (volume : Measure G)]
    [TopologicalSpace X] [BorelSpace X] [CompactSpace X]
    [T2Space X] [SecondCountableTopology X]

/-- At each step the two changes at the ends of the bond may be
unrelated. They must preserve the frame used by that bond, and
preserve the reference law when the directions are kept. -/
theorem source (hN : Even N) {E : X → X → G → ℝ}
    (hE : Measurable (fun p : (X × X) × G => E p.1.1 p.1.2 p.2))
    (hp : ∀ x y g, 0 ≤ E x y g) (hb : ∀ x y g, |E x y g| ≤ 1)
    (hy : ∀ x y, (∫ g, E x y g) = ∫ g, E y x g)
    (hD : ∀ i, FrameMeasurable (D i))
    (hL : ∀ t, Measurable (fun p : History N X G × (ι → ℍ) => L p.1 t p.2))
    (hr : 0 ≤ r) (hr' : r < 1)
    (f g : ZMod N → X × Directions ι → X)
    (hf : ∀ i, MeasurePreserving (fun p => (f i p,p.2)) volume volume)
    (hg : ∀ i, MeasurePreserving (fun p => (g i p,p.2)) volume volume)
    (hd : ∀ i x y a, D i (f i x) (g i y) a = D i x.1 y.1 a)
    {C : ℝ} (h : ∀ w : History N X G, ∀ v : ZMod N → Directions ι,
      physical E (fun _ => false) w * Real.exp (∑ i, L w i (point (v i))) ≤
        Real.exp C * ∏ i, E (f i (w.1 i,v i)) (g i (w.1 (i+1),v (i+1))) (w.2 i)) :
    let T := fun w => physical E (fun _ => false) w * ∫ x, Real.exp (observed r D L w x)
    Integrable T volume ∧ (∫ w, T w) ≤
      Real.exp C * ((∫ x : ZMod N → X, ∏ i, ∫ z, E (x i) (x (i+1)) z) * price ι (r^N)) := by
  intro T
  let K (i : ZMod N) := changeBond (fun p => (f i p,p.2)) (fun p => (g i p,p.2))
    (augmented E (cut r i) (D i))
  have hm (i) : Measurable (K i) := measurable_change (hf i).measurable (hg i).measurable
    (measurable_augmented hE (hD i))
  have hu (i p) : |K i p| ≤ price ι r :=
    augmented_bound (D i) hb (cut_nonneg hr i) (cut_le hr i) hr' _
  have hx : ∀ w, T w ≤ Real.exp C * ∫ v, scan K (fun _ => false) w v := by
    refine integrate_lower hp hm hu hr hr' ?_
    intro w v
    have he : scan K (fun _ => false) w v =
        (∏ i, E (f i (w.1 i,v i)) (g i (w.1 (i+1),v (i+1))) (w.2 i)) *
        ∏ i, joint (cut r i) (framesAt D w i) (v i) (v (i+1)) := by
      rw [scan,← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp only [K,changeBond,augmented,orient,Bool.false_eq_true,ite_false,hd,framesAt]
    rw [he,← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h w v) (Finset.prod_nonneg fun i _ =>
      (joint_pos _ (cut_nonneg hr i) (cut_lt hr' i) _ _).le)
  have ht : Measurable T :=
    (measurable_physical hE _).mul
      ((measurable_observed (r := r) hD hL).exp.stronglyMeasurable.integral_prod_right.measurable)
  have hv := (integrable_scan (fun _ => false) hm hu).const_mul (Real.exp C)
  have hi : Integrable T volume := by
    refine hv.mono' ht.aestronglyMeasurable (ae_of_all _ fun w => ?_)
    have hz : 0 ≤ T w := mul_nonneg (Finset.prod_nonneg fun _ _ => hp _ _ _)
      (integral_nonneg fun _ => (Real.exp_pos _).le)
    rw [Real.norm_eq_abs,abs_of_nonneg hz]
    exact hx w
  refine ⟨hi,(integral_mono hi hv hx).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left
    (comparison hN hE hp hb hy hD (cut_nonneg hr) (cut_le hr) hr' hf hg)
    (Real.exp_pos _).le

end Mettapedia.QuantumTheory.YangMills.SU2Poisson
