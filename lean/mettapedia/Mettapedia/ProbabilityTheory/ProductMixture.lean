import Mettapedia.ProbabilityTheory.KernelEntropy

/-!
# Information required by a product mixture

A product envelope of mass r costs at most log r in relative
entropy. In particular every mixture of r product laws approximating
a joint law in forward relative entropy must pay the mutual information
minus the divergence error. The index need not be observable from
either coordinate.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace Mettapedia.ProbabilityTheory.ProductMixture

section Dominance

variable {Ω : Type*} [MeasurableSpace Ω] {P Q R : Measure Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure R]

private lemma llr_mono {V : Measure Ω} [IsFiniteMeasure V] (hp : P ≪ Q) (h : Q ≤ V) :
    llr P V ≤ᵐ[P] llr P Q := by
  have hq : Q ≪ V := Measure.absolutelyContinuous_of_le h
  have hv := hp.trans hq
  filter_upwards [hv.ae_le (Measure.rnDeriv_mul_rnDeriv (κ := V) hp),
    hv.ae_le (Measure.rnDeriv_le_one_of_le h), hp.ae_le (Measure.rnDeriv_lt_top P Q),
    hv.ae_le (Measure.rnDeriv_lt_top P V), Measure.rnDeriv_pos hv]
    with x hchain hc hf hg hx
  have hd : P.rnDeriv V x ≤ P.rnDeriv Q x := by
    rw [← hchain, Pi.mul_apply]
    exact mul_le_of_le_one_right bot_le hc
  exact Real.log_le_log (ENNReal.toReal_pos hx.ne' hg.ne) (ENNReal.toReal_mono hf.ne hd)

/-- The divergence to a proposal dominated by a multiple of the
reference gives an upper bound on the divergence to the reference.
The singular case uses the extended value of relative entropy. -/
theorem of_domination {r : ℝ≥0∞} (hr : 1 ≤ r) (ht : r ≠ ∞) (h : Q ≤ r • R) :
    klDiv P R ≤ klDiv P Q + ENNReal.ofReal (Real.log r.toReal) := by
  by_cases hh : klDiv P Q = ∞
  · simp [hh]
  obtain ⟨hp, hi⟩ := klDiv_ne_top_iff.mp hh
  have hq : Q ≪ r • R := Measure.absolutelyContinuous_of_le h
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr).ne'
  have hv := hp.trans (Measure.absolutelyContinuous_of_le_smul h)
  let : IsFiniteMeasure (r • R) :=
    ⟨by simp [Measure.smul_apply, lt_top_iff_ne_top.mpr ht]⟩
  have he : llr P R ≤ᵐ[P] fun x => llr P Q x + Real.log r.toReal := by
    filter_upwards [llr_mono hp h, llr_smul_right hv r hr0 ht] with x hx hxe
    rw [hxe] at hx
    linarith
  have hr1 : 0 ≤ Real.log r.toReal :=
    Real.log_nonneg (by simpa using ENNReal.toReal_mono ht hr)
  have hk : Integrable (llr P R) P := by
    have hu : Integrable (fun x => (R.rnDeriv P x).toReal) P := Measure.integrable_toReal_rnDeriv
    refine ((hi.norm.add (integrable_const (Real.log r.toReal))).add hu).mono'
      (stronglyMeasurable_llr _ _).aestronglyMeasurable ?_
    filter_upwards [he, exp_neg_llr hv] with x hx hneg
    simp only [Pi.add_apply, Real.norm_eq_abs]
    have hn := Real.add_one_le_exp (-llr P R x)
    rw [hneg] at hn
    rw [abs_le]
    constructor <;> linarith [ENNReal.toReal_nonneg (a := R.rnDeriv P x), le_abs_self (llr P Q x),
      abs_nonneg (llr P Q x)]
  apply (ENNReal.toReal_le_toReal (klDiv_ne_top hv hk)
    (ENNReal.add_ne_top.mpr ⟨hh, ENNReal.ofReal_ne_top⟩)).mp
  rw [ENNReal.toReal_add hh ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hr1,
    toReal_klDiv_of_measure_eq hv (by simp), toReal_klDiv_of_measure_eq hp (by simp)]
  simpa [integral_add hi (integrable_const (Real.log r.toReal))] using
    integral_mono_ae hk (hi.add (integrable_const (Real.log r.toReal))) he

end Dominance

section Products

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace X] [StandardBorelSpace Y] [Nonempty X] [Nonempty Y]
    (P : Measure (X × Y)) [IsProbabilityMeasure P]

/-- Divergence to a product splits into the two marginal errors and
the intrinsic information shared by the coordinates. -/
theorem split (μ : Measure X) (ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    klDiv P (μ.prod ν) =
      klDiv P.fst μ + (klDiv P (P.fst.prod P.snd) + klDiv P.snd ν) := by
  let κ := P.condKernel
  have hp : P.fst ⊗ₘ κ = P := Measure.disintegrate P κ
  have hy : κ ∘ₘ P.fst = P.snd := by rw [← Measure.snd_compProd, hp]
  have h := KernelEntropy.chain P.fst μ κ (Kernel.const X ν)
  rw [hp, Measure.compProd_const] at h
  simp only [Kernel.const_apply] at h
  have hh := KernelEntropy.common_input κ (Kernel.const X P.snd) P.fst
  rw [hp, Measure.compProd_const] at hh
  simp only [Kernel.const_apply] at hh
  rw [h, KernelEntropy.independent_update P.fst κ ν, hy, hh]

/-- A bound valid for any proposal below a scaled product measure. -/
theorem envelope {Q : Measure (X × Y)} [IsProbabilityMeasure Q]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {r : ℝ≥0∞} (hr : 1 ≤ r) (ht : r ≠ ∞) (h : Q ≤ r • μ.prod ν) :
    klDiv P (P.fst.prod P.snd) ≤ klDiv P Q + ENNReal.ofReal (Real.log r.toReal) := by
  have hb := of_domination (P := P) hr ht h
  rw [split] at hb
  exact (le_add_left (le_add_right le_rfl)).trans hb

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- At most one log-cardinality of information can be kept by a finite
mixture of products. The mixing weights are absorbed in the left
factors. In particular components of weight zero are allowed. -/
theorem rank {Q : Measure (X × Y)} [IsProbabilityMeasure Q]
    (μ : ι → Measure X) (ν : ι → Measure Y) [∀ i, IsProbabilityMeasure (ν i)]
    (hmix : Q = Measure.sum fun i => (μ i).prod (ν i)) :
    klDiv P (P.fst.prod P.snd) ≤
      klDiv P Q + ENNReal.ofReal (Real.log (Fintype.card ι)) := by
  let r : ℝ≥0∞ := Fintype.card ι
  have hr : 1 ≤ r := by
    dsimp [r]
    exact_mod_cast (show 1 ≤ Fintype.card ι from Fintype.card_pos)
  have ht : r ≠ ∞ := ENNReal.natCast_ne_top _
  have hn : r ≠ 0 := (zero_lt_one.trans_le hr).ne'
  let β := r⁻¹ • Measure.sum ν
  have hs : Measure.sum ν Set.univ = r := by
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp [r]
  let : IsProbabilityMeasure β :=
    ⟨by rw [show β = _ from rfl, Measure.smul_apply, smul_eq_mul, hs, ENNReal.inv_mul_cancel hn ht]⟩
  have hx : Q.fst = Measure.sum μ := by
    rw [hmix, Measure.fst_sum]
    simp only [Measure.fst_prod]
  have hb : Q ≤ r • Q.fst.prod β := by
    rw [← Measure.prod_smul_right]
    have he : r • β = Measure.sum ν := by
      rw [show β = r⁻¹ • Measure.sum ν from rfl, smul_smul, ENNReal.mul_inv_cancel hn ht, one_smul]
    rw [he, hx, Measure.prod_sum_left, hmix, Measure.sum_fintype, Measure.sum_fintype]
    apply Finset.sum_le_sum
    intro i _
    apply Measure.prod_mono le_rfl
    rw [Measure.sum_fintype]
    exact Finset.single_le_sum (f := ν) (fun _ _ => bot_le) (Finset.mem_univ i)
  simpa only [r, ENNReal.toReal_natCast] using envelope P hr ht hb

variable [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (π : Measure ι) [IsProbabilityMeasure π] (κ : Kernel ι (X × Y)) [IsMarkovKernel κ]

omit [StandardBorelSpace X] [StandardBorelSpace Y] [Nonempty X] [Nonempty Y]
    [Nonempty ι] [IsProbabilityMeasure π] in
theorem independent_mixture :
    (κ.fst ×ₖ κ.snd) ∘ₘ π =
      Measure.sum fun i => (π {i} • (κ i).fst).prod (κ i).snd := by
  rw [Measure.comp_eq_sum_of_countable]
  congr 1
  funext i
  rw [Kernel.prod_apply, Kernel.fst_apply, Kernel.snd_apply, Measure.prod_smul_left]
  rfl

omit [Nonempty ι] [Nonempty X] [Nonempty Y] in
/-- Sampling the two conditional marginals independently from the
same report costs at most the conditional mutual information. -/
theorem approximation :
    klDiv (κ ∘ₘ π) ((κ.fst ×ₖ κ.snd) ∘ₘ π) ≤
      ∑ i, klDiv (κ i) ((κ i).fst.prod (κ i).snd) * π {i} := by
  have h := KernelEntropy.observe π π κ (κ.fst ×ₖ κ.snd)
  rw [klDiv_self, zero_add, lintegral_fintype] at h
  simp only [Kernel.prod_apply, Kernel.fst_apply, Kernel.snd_apply] at h
  exact h

/-- An observation with a finite alphabet can remove at most the
logarithm of its alphabet size from the shared information. -/
theorem information :
    klDiv (κ ∘ₘ π) ((κ ∘ₘ π).fst.prod (κ ∘ₘ π).snd) ≤
      (∑ i, klDiv (κ i) ((κ i).fst.prod (κ i).snd) * π {i}) +
        ENNReal.ofReal (Real.log (Fintype.card ι)) := by
  exact (rank (κ ∘ₘ π) _ _ (independent_mixture π κ)).trans
    (add_le_add_left (approximation π κ) _)

end Products
end Mettapedia.ProbabilityTheory.ProductMixture
