import Mettapedia.QuantumTheory.YangMills.TransferProduct
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Probability.Independence.Basic

/-!
# Reflection comparison for bounded measurable factors

Reflection can be used after a measurable choice of coordinates.
On a circle of even positive length the endpoints of each individual
edge are distinct. Continuous approximation therefore only requires
convergence almost everywhere under a pair of independent slices.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open Mettapedia.Analysis.CyclicReflection

namespace Mettapedia.QuantumTheory.YangMills.CompactTransferGap.IntegralKernel

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
  {N : ℕ} [NeZero N] {M : ℝ}

section Approx

variable [TopologicalSpace X] [BorelSpace X] [CompactSpace X]
    [T2Space X] [SecondCountableTopology X]

private theorem approx {f : X → ℝ} (hf : Measurable f) (hM : 0 ≤ M) (hb : ∀ x, |f x| ≤ M) :
    ∃ g : ℕ → C(X,ℝ), (∀ n x, |g n x| ≤ M) ∧
      ∀ᵐ x ∂μ, Tendsto (fun n => g n x) atTop (𝓝 (f x)) := by
  have hm := memLp_of_bounded (ae_of_all μ fun x => abs_le.mp (hb x)) hf.aestronglyMeasurable 1
  have hd := ContinuousMap.toLp_denseRange ℝ μ (p := 1) ℝ (by simp)
  obtain ⟨u,hu,hu'⟩ := mem_closure_iff_seq_limit.mp (hd (hm.toLp f))
  choose v hv using hu
  obtain ⟨φ,_,ht⟩ := (tendstoInMeasure_of_tendsto_Lp hu').exists_seq_tendsto_ae
  refine ⟨fun n => ⟨fun x => max (-M) (min M (v (φ n) x)), by fun_prop⟩, ?_, ?_⟩
  · intro n x
    exact abs_le.mpr ⟨le_max_left _ _,max_le ((neg_nonpos.mpr hM).trans hM) (min_le_left _ _)⟩
  · have he (n : ℕ) : ∀ᵐ x ∂μ, u n x = v n x := by
      rw [← hv n]
      exact ContinuousMap.coeFn_toLp μ (v n)
    filter_upwards [ht,hm.coeFn_toLp,ae_all_iff.mpr he] with x hx h1 h2
    simp_rw [h1,h2] at hx
    simpa only [ContinuousMap.coe_mk,min_eq_right (abs_le.mp (hb x)).2,
      max_eq_right (abs_le.mp (hb x)).1] using
      (tendsto_const_nhds (x := -M)).max ((tendsto_const_nhds (x := M)).min hx)

end Approx

omit [NeZero N] in
private theorem preserve_pair {ι : Type*} [Fintype ι] {i j : ι} (h : i ≠ j) :
    MeasurePreserving (fun x : ι → X => (x i,x j)) (Measure.pi (fun _ => μ)) (μ.prod μ) := by
  have hi := measurePreserving_eval (fun _ : ι => μ) i
  have hj := measurePreserving_eval (fun _ : ι => μ) j
  have hu : iIndepFun (fun k : ι => fun x : ι → X => x k) (Measure.pi (fun _ => μ)) :=
    iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  refine ⟨by fun_prop,?_⟩
  rw [(hu.indepFun h).map_prod_eq_prod_map_map hi.measurable.aemeasurable
    hj.measurable.aemeasurable,hi.map_eq,hj.map_eq]

def orient (b : Bool) (x y : X) := if b then (y,x) else (x,y)

def direction (i : ZMod N) : Bool := decide (i.val % 2 = 1)

theorem direction_next (hN : Even N) (i : ZMod N) :
    direction (i+1) = !(direction i) := by
  have he : (i+1).val = (i.val+1) % N := by
    rw [← ZMod.val_natCast,Nat.cast_add,Nat.cast_one,ZMod.natCast_zmod_val]
  have hi := ZMod.val_lt i
  obtain ⟨k,hk⟩ := hN
  unfold direction
  rw [he]
  by_cases h : i.val + 1 = N
  · rw [h,Nat.mod_self]
    simp
    omega
  · rw [Nat.mod_eq_of_lt (show i.val+1 < N by omega)]
    apply Bool.eq_iff_iff.mpr
    simp
    omega

private theorem index_ne (hN : Even N) (i : ZMod N) : i ≠ i+1 := by
  intro hi
  have hh := direction_next hN i
  rw [← hi] at hh
  cases h : direction i <;> simp [h] at hh

def circle (K : ZMod N → X × X → ℝ) (b : ZMod N → Bool) :=
  ∫ u : ZMod N → X, ∏ i, K i (orient (b i) (u i) (u (i+1))) ∂Measure.pi (fun _ => μ)

omit [NeZero N] in
theorem measurable_orient (b : Bool) : Measurable (fun x : X × X => orient b x.1 x.2) := by
  cases b <;> simp only [orient,Bool.false_eq_true,ite_true,ite_false] <;> fun_prop

theorem circle_measurable (K : ZMod N → X × X → ℝ) (b : ZMod N → Bool)
    (hk : ∀ i, Measurable (K i)) :
    Measurable (fun u : ZMod N → X => ∏ i, K i (orient (b i) (u i) (u (i+1)))) :=
  Finset.measurable_prod _ fun i _ =>
    (hk i).comp ((measurable_orient _).comp
      ((measurable_pi_apply i).prodMk (measurable_pi_apply (i+1))))

theorem circle_tendsto (hN : Even N) (b : ZMod N → Bool)
    (K : ℕ → ZMod N → X × X → ℝ) (A : ZMod N → X × X → ℝ)
    (hK : ∀ n i, Measurable (K n i)) (hb : ∀ n i x, |K n i x| ≤ M)
    (h : ∀ i, ∀ᵐ p ∂μ.prod μ, Tendsto (fun n => K n i p) atTop (𝓝 (A i p))) :
    Tendsto (fun n => circle μ (K n) b) atTop (𝓝 (circle μ A b)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => ∏ _i : ZMod N, M)
    (fun n => (circle_measurable (K n) b (hK n)).aestronglyMeasurable)
    (integrable_const _) (fun n => ae_of_all _ fun u => ?_) ?_
  · rw [Real.norm_eq_abs,Finset.abs_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => hb n i _)
  · have he (i : ZMod N) : MeasurePreserving
        (fun u : ZMod N → X => orient (b i) (u i) (u (i+1))) (Measure.pi (fun _ => μ)) (μ.prod μ) := by
      cases hi : b i
      · exact preserve_pair μ (index_ne hN i)
      · exact preserve_pair μ (index_ne hN i).symm
    filter_upwards [ae_all_iff.mpr (fun i => (he i).quasiMeasurePreserving.ae (h i))] with u hu
    exact tendsto_finsetProd _ fun i _ => hu i

open StrongCouplingTransferGap.CyclicMatrix (residueEquiv)

private theorem list_direction (n : ℕ) (b : Bool) :
    List.ofFn (fun i : Fin n => if i.val % 2 = 1 then !b else b) =
      alternating Bool.not b n := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ,alternating,← ih (!b)]
    refine congrArg (b :: ·) (congrArg List.ofFn ?_)
    funext j
    rw [Fin.val_succ,Bool.not_not]
    split <;> split <;> first | rfl | omega

variable [TopologicalSpace X] [BorelSpace X] [CompactSpace X]
    [T2Space X] [SecondCountableTopology X]

omit [T2Space X] in
theorem circle_alternating (A : C(X × X,ℝ)) {n : ℕ} (hN : N = 2*(n+1)) :
    circle μ (fun _ => A) (direction (N := N)) =
      diagonal μ (kernelPower μ (convolution μ A (flipKernel A)) n) := by
  let K (b : Bool) := if b then flipKernel A else A
  have ht : Function.Involutive Bool.not := Bool.not_not
  have hk (b : Bool) : K (!b) = flipKernel (K b) := by cases b <;> rfl
  have he (u : ZMod N → X) :
      (∏ i, A (orient (direction i) (u i) (u (i+1)))) =
        ∏ i, K (direction i) (u i,u (i+1)) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    cases direction i <;> rfl
  have ho : List.ofFn (direction ∘ residueEquiv N) = alternating Bool.not false N := by
    rw [← list_direction]
    apply congrArg List.ofFn
    funext i
    simp [direction,residueEquiv,ZMod.val_natCast_of_lt i.isLt]
  unfold circle
  simp_rw [he]
  rw [integral_word K μ direction,cycleWord,ho,hN,alternating_power μ ht hk]
  rfl

/-- No symmetry or sign hypothesis is needed on the measurable factors. -/
theorem circle_reflect (hN : Even N) (A : ZMod N → X × X → ℝ)
    (hA : ∀ i, Measurable (A i)) (hM : 0 ≤ M) (hb : ∀ i p, |A i p| ≤ M) :
    ∃ i, circle μ A (fun _ => false) ≤ circle μ (fun _ => A i) (direction (N := N)) := by
  choose g hg ht using fun i => approx (μ.prod μ) (hA i) hM (hb i)
  let K (n : ℕ) (i : ZMod N) := g i n
  let L (n : ℕ) (i : ZMod N) := (K n i : X × X → ℝ)
  have he (n : ℕ) :
      ∃ i, circle μ (L n) (fun _ => false) ≤ circle μ (fun _ => L n i) (direction (N := N)) := by
    obtain ⟨k,hk⟩ := hN
    have hz := NeZero.ne N
    have hw : N = 2*(k-1+1) := by omega
    obtain ⟨i,hi⟩ := integral_reflect μ (K n) hw
    exact ⟨i,hi.trans_eq (circle_alternating μ _ hw).symm⟩
  have ha := circle_tendsto μ hN (fun _ => false) L A (fun n i => (K n i).continuous.measurable)
    (fun n i => hg i n) ht
  have hc (i : ZMod N) := circle_tendsto μ hN (direction (N := N)) (fun n _ => L n i)
    (fun _ => A i) (fun n _ => (K n i).continuous.measurable) (fun n _ => hg i n) (fun _ => ht i)
  by_contra! h
  obtain ⟨n,hn⟩ := (eventually_all.mpr (fun i => (hc i).eventually_lt ha (h i))).exists
  obtain ⟨i,hi⟩ := he n
  exact (hn i).not_ge hi

omit [TopologicalSpace X] [BorelSpace X] [CompactSpace X]
    [T2Space X] [SecondCountableTopology X] in
theorem circle_change (hN : Even N) {A B : X × X → ℝ} (hA : Measurable A) {f g : X → X}
    (hf : MeasurePreserving f μ μ) (hg : MeasurePreserving g μ μ)
    (he : ∀ x y, B (x,y) = A (f x,g y)) :
    circle μ (fun _ => B) (direction (N := N)) = circle μ (fun _ => A) (direction (N := N)) := by
  let d (i : ZMod N) := if direction i then g else f
  have hh (i : ZMod N) : MeasurePreserving (d i) μ μ := by unfold d; split <;> assumption
  have hm := measurePreserving_pi (fun _ => μ) (fun _ => μ) hh
  have hx (u : ZMod N → X) (i : ZMod N) :
      B (orient (direction i) (u i) (u (i+1))) =
        A (orient (direction i) (d i (u i)) (d (i+1) (u (i+1)))) := by
    unfold d
    rw [direction_next hN]
    cases direction i <;> exact he _ _
  have hw := integral_map (μ := Measure.pi (fun _ : ZMod N => μ)) hm.measurable.aemeasurable
    (circle_measurable (fun _ => A) (direction (N := N)) (fun _ => hA)).aestronglyMeasurable
  rw [hm.map_eq] at hw
  unfold circle
  simp_rw [hx]
  exact hw.symm

end Mettapedia.QuantumTheory.YangMills.CompactTransferGap.IntegralKernel
