import Mettapedia.QuantumTheory.YangMills.TransferMeasurable

/-!
# Reflection with extra slice and bond variables

First integrate each independent bond variable between two joint
slices. After reflection, the changes on each end of a chosen bond
cancel in the alternating product. Unfolding puts the auxiliary
slice variables on the inside, at fixed physical configuration.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory
namespace Mettapedia.QuantumTheory.YangMills.CompactTransferGap.IntegralKernel

abbrev History (N : ℕ) (X G : Type*) := (ZMod N → X) × (ZMod N → G)

abbrev Bond (X V G : Type*) := ((X × V) × (X × V)) × G

variable {X V G : Type*} {N : ℕ} [NeZero N] {M : ℝ}

def scan (F : ZMod N → Bond X V G → ℝ) (b : ZMod N → Bool)
    (w : History N X G) (v : ZMod N → V) : ℝ :=
  ∏ i, F i (orient (b i) (w.1 i,v i) (w.1 (i+1),v (i+1)), w.2 i)

theorem scan_bound {F : ZMod N → Bond X V G → ℝ} (b : ZMod N → Bool)
    (hb : ∀ i p, |F i p| ≤ M) (w : History N X G) (v : ZMod N → V) :
    |scan F b w v| ≤ ∏ _i : ZMod N, M := by
  rw [scan,Finset.abs_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => hb i _

section Bounded

variable {S : Type*} [MeasureSpace S] [IsProbabilityMeasure (volume : Measure S)]

theorem integrable_bounded {f : S → ℝ} (hf : Measurable f) (hb : ∀ x, |f x| ≤ M) :
    Integrable f volume :=
  memLp_one_iff_integrable.mp
    (memLp_of_bounded (ae_of_all _ fun x => abs_le.mp (hb x)) hf.aestronglyMeasurable 1)

theorem integral_bounded {f : S → ℝ} (hb : ∀ x, |f x| ≤ M) : |∫ x, f x| ≤ M := by
  refine (abs_integral_le_integral_abs).trans ?_
  simpa only [integral_const,probReal_univ,one_smul] using integral_mono_of_nonneg
    (ae_of_all volume fun x => abs_nonneg (f x)) (integrable_const M) (ae_of_all _ hb)

end Bounded

variable [MeasureSpace X] [MeasureSpace G] [MeasureSpace V]

theorem measurable_scan {F : ZMod N → Bond X V G → ℝ} (b : ZMod N → Bool)
    (hf : ∀ i, Measurable (F i)) : Measurable (Function.uncurry (scan F b)) := by
  unfold Function.uncurry scan
  apply Finset.measurable_prod
  intro i _
  cases h : b i <;> simp only [orient, Bool.false_eq_true, ite_true, ite_false] <;> fun_prop

variable [IsProbabilityMeasure (volume : Measure X)] [IsProbabilityMeasure (volume : Measure V)]
  [IsProbabilityMeasure (volume : Measure G)]

def marginal (F : Bond X V G → ℝ) (p : (X × V) × (X × V)) : ℝ :=
  ∫ g : G, F (p,g)

omit [IsProbabilityMeasure (volume : Measure X)] [IsProbabilityMeasure (volume : Measure V)] in
theorem measurable_marginal {F : Bond X V G → ℝ} (h : Measurable F) :
    Measurable (marginal F) := h.stronglyMeasurable.integral_prod_right'.measurable

theorem integrable_scan {F : ZMod N → Bond X V G → ℝ} (b : ZMod N → Bool)
    (hf : ∀ i, Measurable (F i)) (hb : ∀ i p, |F i p| ≤ M) :
    Integrable (fun w : History N X G => ∫ v, scan F b w v) volume :=
  (integrable_bounded (measurable_scan b hf)
    (fun p => scan_bound b hb p.1 p.2)).integral_prod_left

theorem circle_scan {F : ZMod N → Bond X V G → ℝ} (b : ZMod N → Bool)
    (hf : ∀ i, Measurable (F i)) (hb : ∀ i p, |F i p| ≤ M) :
    circle volume (fun i => marginal (F i)) b = ∫ w : History N X G, ∫ v, scan F b w v := by
  let f := fun u : ZMod N → X × V =>
    ∏ i, marginal (F i) (orient (b i) (u i) (u (i+1)))
  have he (x : ZMod N → X) (v : ZMod N → V) :
      f (fun i => (x i,v i)) = ∫ g : ZMod N → G, scan F b (x,g) v :=
    (integral_fintype_prod_volume_eq_prod (E := fun _ : ZMod N => G)
      (fun i g => F i (orient (b i) (x i,v i) (x (i+1),v (i+1)),g))).symm
  let e := MeasurableEquiv.arrowProdEquivProdArrow X V (ZMod N)
  have hc : Integrable (fun p => f (e.symm p)) volume := by
    refine integrable_bounded
      ((circle_measurable _ b (fun i => measurable_marginal (hf i))).comp e.symm.measurable)
      (M := ∏ _i : ZMod N, M) ?_
    intro p
    rw [Finset.abs_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
      fun i _ => integral_bounded fun g => hb i _
  have hs : Integrable (fun w : History N X G => ∫ v, scan F b w v) volume :=
    integrable_scan b hf hb
  change (∫ u, f u) = _
  rw [← (volume_measurePreserving_arrowProdEquivProdArrow X V (ZMod N)).symm.integral_comp' f]
  refine (integral_prod _ hc).trans (Eq.trans ?_ (integral_prod _ hs).symm)
  apply integral_congr_ae
  filter_upwards with x
  change (∫ v : ZMod N → V, f (fun i => (x i,v i))) = _
  simp_rw [he]
  refine integral_integral_swap ?_
  exact integrable_bounded ((measurable_scan b hf).comp
    (show Measurable (fun p : (ZMod N → V) × (ZMod N → G) => ((x,p.2),p.1)) by fun_prop))
    (fun p => scan_bound b hb (x,p.2) p.1)

def changeBond (f g : X × V → X × V) (F : Bond X V G → ℝ) (p : Bond X V G) :=
  F ((f p.1.1,g p.1.2),p.2)

omit [IsProbabilityMeasure (volume : Measure X)] [IsProbabilityMeasure (volume : Measure V)]
    [IsProbabilityMeasure (volume : Measure G)] in
theorem measurable_change {f g : X × V → X × V} {F : Bond X V G → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hF : Measurable F) :
    Measurable (changeBond f g F) := by
  unfold changeBond
  fun_prop

variable [TopologicalSpace X] [BorelSpace X] [CompactSpace X]
    [T2Space X] [SecondCountableTopology X]
    [TopologicalSpace V] [BorelSpace V] [CompactSpace V]
    [T2Space V] [SecondCountableTopology V]

theorem scan_changes (hN : Even N) {F : ZMod N → Bond X V G → ℝ}
    (hF : ∀ i, Measurable (F i)) (hM : 0 ≤ M) (hb : ∀ i p, |F i p| ≤ M)
    {f g : ZMod N → X × V → X × V}
    (hf : ∀ i, MeasurePreserving (f i) volume volume)
    (hg : ∀ i, MeasurePreserving (g i) volume volume) :
    ∃ i, (∫ w : History N X G, ∫ v, scan (fun t => changeBond (f t) (g t) (F t))
      (fun _ => false) w v) ≤
      ∫ w : History N X G, ∫ v, scan (fun _ => F i) (direction (N := N)) w v := by
  let L (i : ZMod N) := changeBond (f i) (g i) (F i)
  have hl (i) : Measurable (L i) :=
    measurable_change (hf i).measurable (hg i).measurable (hF i)
  have hu (i p) : |L i p| ≤ M := hb i _
  obtain ⟨i,hi⟩ := circle_reflect volume hN (fun t => marginal (L t))
    (fun t => measurable_marginal (hl t)) hM
    (fun t p => integral_bounded fun g => hu t (p,g))
  have he (x y) : marginal (L i) (x,y) = marginal (F i) (f i x,g i y) := rfl
  rw [circle_change volume hN (measurable_marginal (hF i)) (hf i) (hg i) he,
    circle_scan _ hl hu,circle_scan _ (fun _ => hF i) (fun _ => hb i)] at hi
  exact ⟨i,hi⟩

end Mettapedia.QuantumTheory.YangMills.CompactTransferGap.IntegralKernel
