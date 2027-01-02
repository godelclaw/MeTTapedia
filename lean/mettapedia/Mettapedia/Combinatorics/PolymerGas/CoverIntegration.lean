import Mettapedia.Combinatorics.PolymerGas.CoverPackets

/-!
# An exact nonlinear estimate for integration over product noise

The input exponential is expanded into connected packets of increments.
Their activities are joint moments under a single noise configuration.
Subtracting the sum of the mean log weights leaves a sum of local
functions with a quadratic site budget in the real Taylor norm.
-/

noncomputable section
set_option autoImplicit false

open Filter Finset MeasureTheory Mettapedia.Analysis Topology
open scoped Classical

namespace Mettapedia.Combinatorics.PolymerGas

open SubsetExpansion

variable {V X : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
private theorem partition_reindex (S : Finset V) (supp : V → Finset X) (w : V → ℝ) :
    partitionFunction (plaquetteGraph (fun p : ↥S => supp p.val)) (fun p => w p.val) univ =
      partitionFunction (plaquetteGraph supp) w S := by
  let f : ↥S → V := Subtype.val
  have hf : Function.Injective f := Subtype.val_injective
  have he : univ.image f = S := by ext; simp [f]
  have hs : S.powerset = univ.powerset.image (fun U => U.image f) := by
    simpa only [he] using (powerset_image (s := (univ : Finset ↥S)) (f := f))
  unfold partitionFunction
  rw [hs, sum_image (Finset.image_injective hf).injOn]
  apply sum_congr rfl
  intro I _
  have hc : IsCompatible (plaquetteGraph (fun p : ↥S => supp p.val)) I ↔
      IsCompatible (plaquetteGraph supp) (I.image f) := by
    constructor
    · intro h i hi j hj hadj
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hj
      exact h p hp q hq ⟨fun h => hadj.1 (congrArg f h), hadj.2⟩
    · intro h p hp q hq hadj
      exact h (f p) (mem_image_of_mem f hp) (f q) (mem_image_of_mem f hq)
        ⟨fun h => hadj.1 (hf h), hadj.2⟩
  rw [prod_image hf.injOn, if_congr hc rfl rfl]

private theorem sum_singletonPart (supp : V → Finset X) (u : V → ℝ) :
    ∑ S ∈ connectedPlaquettes supp, singletonPart u S = ∑ i, u i := by
  unfold singletonPart
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  have hc : {i} ∈ connectedPlaquettes supp := by
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [coe_singleton]
    exact SimpleGraph.Connected.of_subsingleton
  simp [hc]

namespace Packet

variable (supp : V → Finset X)

private theorem sum_linear_all (u : V → ℝ) : ∑ p, linear supp u p = ∑ i, u i := by
  symm
  have hi : Function.Injective (single supp) := by
    intro i j h
    simpa [single] using congrArg Subtype.val h
  apply Eq.trans (b := ∑ p ∈ univ.image (single supp), linear supp u p)
  · rw [sum_image hi.injOn]
    simp
  · apply sum_subset (subset_univ _)
    intro p _ hs
    have hc : p.val.card ≠ 1 := by
      intro h
      obtain ⟨i,hi'⟩ := card_eq_one.mp h
      exact hs (mem_image.mpr ⟨i,mem_univ _,Subtype.ext hi'.symm⟩)
    simp [linear,hc]

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure Ω) (f : V → Ω → E → ℝ)

def activity (p : Label supp) (x : E) :=
  ∫ w, ∏ i ∈ p.val, (Real.exp (f i w x) - 1) ∂μ

def mean (i : V) (x : E) := ∫ w, f i w x ∂μ

/-- Output on one set of packet labels, keeping all repeated terms. -/
def nonlinear (S : Finset (Label supp)) (x : E) :=
  regularLog (reads supp) (fun p => activity supp μ f p x) S -
    singletonPart (linear supp (fun i => mean μ f i x)) S

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Each output term is determined by the original labels occurring
in its packets. This also applies to the dependence on retained fields. -/
theorem nonlinear_local (S : Finset (Label supp)) (x y : E)
    (he : ∀ p ∈ S, ∀ i ∈ p.val, ∀ w, f i w x = f i w y) :
    nonlinear supp μ f S x = nonlinear supp μ f S y := by
  unfold nonlinear
  refine congrArg₂ (fun a b : ℝ => a - b) ?_ ?_
  · apply coefficient_eq_of_subset
    intro U hu
    apply congrArg Real.log
    apply partitionFunction_congr
    intro p hp
    have hh := he p (hu (mem_inter.mp hp).2)
    exact integral_congr_ae (ae_of_all _ fun w => prod_congr rfl fun i hi => by rw [hh i hi w])
  · apply sum_congr rfl
    intro p _
    by_cases h : S = {p}
    · simp only [h, ite_true, linear, total]
      congr 1
      apply sum_congr rfl
      intro i hi
      exact integral_congr_ae (ae_of_all _ (he p (by simp [h]) i hi))
    simp [h]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem reconstruction {x : E}
    (hp : ∀ L, 0 < partitionFunction (plaquetteGraph (reads supp))
      (fun p => activity supp μ f p x) L) :
    Real.log (partitionFunction (plaquetteGraph (reads supp))
        (fun p => activity supp μ f p x) univ) =
      (∑ i, mean μ f i x) + ∑ S ∈ connectedPlaquettes (reads supp), nonlinear supp μ f S x := by
  have hh := sum_regularLog (reads supp) (fun p => activity supp μ f p x) hp ∅
  simp only [disjoint_empty_right, filter_true, regularPartition] at hh
  simp only [nonlinear, sum_sub_distrib, hh, sum_singletonPart, sum_linear_all]
  ring

variable [IsProbabilityMeasure μ] [FiniteDimensional ℝ E]
    {x : E} {s : Set E} {n : ℕ} {R : ℝ} {m : V → ℝ}
    (hs : IsOpen s) (hx : x ∈ s) (hR : 0 < R)
    (hM : ∀ i, ∀ y ∈ s, Measurable fun w => f i w y)
    (hf : ∀ i w, ∀ y ∈ s, ContDiffAt ℝ n (f i w) y)
    (hb : ∀ i w, ∀ y ∈ s, taylorSize n R (f i w) y ≤ m i)

include hs hx hR hM hf hb

theorem activity_bound (p : Label supp) :
    ContDiffAt ℝ n (activity supp μ f p) x ∧
    taylorSize n R (activity supp μ f p) x ≤ budget supp m p := by
  refine taylorSize_integral (μ := μ)
    (h := fun w y => ∏ i ∈ p.val, (Real.exp (f i w y) - 1)) hs hx hR ?_ ?_ ?_
  · intro y hy
    exact (Finset.measurable_prod _ fun i _ =>
      ((hM i y hy).exp.sub measurable_const)).stronglyMeasurable
  · intro w y hy
    exact contDiffAt_prod (f := fun i y => Real.exp (f i w y) - 1) fun i _ => (hf i w y hy).exp.sub contDiffAt_const
  · intro w y hy
    exact taylorSize_prod (f := fun i z => Real.exp (f i w z) - 1) p.val hR
      (fun i => (hf i w y hy).exp.sub contDiffAt_const)
      (fun i => taylorSize_exp_increment hR (hf i w y hy) (hb i w y hy))

omit [Fintype V] [DecidableEq V] in
theorem mean_bound (i : V) :
    ContDiffAt ℝ n (mean μ f i) x ∧ taylorSize n R (mean μ f i) x ≤ m i :=
  taylorSize_integral hs hx hR (fun y hy => (hM i y hy).stronglyMeasurable)
    (hf i) (hb i)

private theorem local_increment (i : V) :
    taylorSize n R (fun y => activity supp μ f (single supp i) y - mean μ f i y) x ≤
      Real.exp (m i) - 1 - m i := by
  have he : (fun y => activity supp μ f (single supp i) y - mean μ f i y) =ᶠ[𝓝 x]
      fun y => ∫ w, (Real.exp (f i w y) - 1 - f i w y) ∂μ := by
    filter_upwards [hs.eventually_mem hx] with y hy
    have hu : Integrable (fun w => f i w y) μ :=
      Integrable.of_bound (hM i y hy).aestronglyMeasurable (m i) (ae_of_all _ fun w =>
        (value_le_taylorSize hR.le _ _ _).trans (hb i w y hy))
    have hv : Integrable (fun w => Real.exp (f i w y) - 1) μ :=
      Integrable.of_bound ((hM i y hy).exp.sub (measurable_const (a := (1:ℝ)))).aestronglyMeasurable (Real.exp (m i)-1)
        (ae_of_all _ fun w => (value_le_taylorSize hR.le n (fun v => Real.exp (f i w v) - 1) y).trans
          (taylorSize_exp_increment hR (hf i w y hy) (hb i w y hy)))
    simp only [activity, single, prod_singleton, mean, integral_sub hv hu]
  have h := (taylorSize_integral (μ := μ)
    (h := fun w y => Real.exp (f i w y) - 1 - f i w y) hs hx hR
    (fun y hy => (((hM i y hy).exp.sub measurable_const).sub (hM i y hy)).stronglyMeasurable)
    (fun w y hy => ((hf i w y hy).exp.sub contDiffAt_const).sub (hf i w y hy))
    (fun w y hy => taylorSize_exp_remainder hR (hf i w y hy) (hb i w y hy))).2
  apply le_trans _ h
  unfold taylorSize taylorCost
  refine le_of_eq (sum_congr rfl fun k _ => ?_)
  dsimp only
  rw [(he.iteratedFDeriv ℝ k).eq_of_nhds]

/-- Local comparison including noise shared by overlapping labels. This
part uses no independence. -/
theorem nonlinear_bound {a : Label supp → ℝ}
    (hk : KoteckyPreissCondition (plaquetteGraph (reads supp))
      (fun p => ((-budget supp m p : ℝ) : ℂ)) a) :
    (∀ L, 0 < partitionFunction (plaquetteGraph (reads supp))
      (fun p => activity supp μ f p x) L) ∧
    ∀ S, ContDiffAt ℝ n (nonlinear supp μ f S) x ∧
      taylorSize n R (nonlinear supp μ f S) x ≤ remainder supp m S := by
  let l := fun p y => linear supp (fun i => mean μ f i y) p
  have ha := activity_bound supp μ f hs hx hR hM hf hb
  have hu := mean_bound μ f hs hx hR hM hf hb
  have hp := partitionFunction_pos_of_dobrushin (a := fun p => activity supp μ f p x)
    ((dobrushinCondition_of_koteckyPreiss hk).mono_activity
      (fun p => by
        simp only [Complex.norm_real, Real.norm_eq_abs]
        rw [abs_neg, ← Real.norm_eq_abs]
        exact ((value_le_taylorSize hR.le _ _ _).trans (ha p).2).trans (le_abs_self _)))
  refine ⟨hp, fun S => ?_⟩
  have he (p : Label supp) : ContDiffAt ℝ n (l p) x ∧
      taylorSize n R (fun y => activity supp μ f p y - l p y) x ≤
        budget supp m p - linear supp m p := by
    by_cases h : p.val.card = 1
    · obtain ⟨i,hi⟩ := card_eq_one.mp h
      rw [show p = single supp i from Subtype.ext hi]
      simp only [l, linear_single]
      exact ⟨(hu i).1, by simpa [budget, single] using local_increment supp μ f hs hx hR hM hf hb i⟩
    · simp only [l, linear, h, ↓reduceIte, sub_zero]
      exact ⟨contDiffAt_const, (ha p).2⟩
  constructor
  · refine (smooth_regularLog (reads supp) (f := activity supp μ f)
      (fun p => (ha p).1) hp S).sub ?_
    apply ContDiffAt.sum
    intro p _
    split_ifs
    · exact (he p).1
    exact contDiffAt_const
  exact le_sub_iff_add_le.mpr (regularLog_sub_singleton (reads supp)
    (f := activity supp μ f) (l := l) hR (fun p => (ha p).1) (fun p => (he p).1)
    (fun p => (ha p).2) (fun p => (he p).2) hk S)

omit hs hx hR hM hf hb

variable [Fintype X] {H : Type*} [MeasurableSpace H] (ν : Measure H) [IsProbabilityMeasure ν]
    (F : V → (X → H) → E → ℝ)

omit [FiniteDimensional ℝ E] [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem integral_eq (base : H) (hne : ∀ i, (supp i).Nonempty)
    (hν : ∀ i, Measurable fun w => F i w x)
    (hlocal : ∀ i u v, (∀ z ∈ supp i, u z = v z) → F i u x = F i v x)
    (hval : ∀ i w, |F i w x| ≤ m i) :
    let P := Measure.pi fun _ : X => ν
    (∫ w, Real.exp (∑ i, F i w x) ∂P) =
      partitionFunction (plaquetteGraph (reads supp)) (fun p => activity supp P F p x) univ := by
  let g (i) (w : X → H) := Real.exp (F i w x) - 1
  have hg (i) : Measurable (g i) := (hν i).exp.sub measurable_const
  have hl (i) (u v : X → H) (h : ∀ z ∈ supp i, u z = v z) : g i u = g i v := by
    unfold g
    rw [hlocal i u v h]
  have hb (i w) : ‖g i w‖ ≤ Real.exp (m i) + 1 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact add_le_add_left (Real.exp_le_exp.mpr ((le_abs_self _).trans (hval i w))) _
  have ht (Γ : Finset (Finset V)) :
      Integrable (fun w => ∏ p ∈ Γ, ∏ i ∈ p, g i w) (Measure.pi fun _ : X => ν) := by
    have hu : Measurable (fun w => ∏ p ∈ Γ, ∏ i ∈ p, g i w) :=
      Finset.measurable_prod _ fun p _ => Finset.measurable_prod _ fun i _ => hg i
    refine Integrable.of_bound hu.aestronglyMeasurable
      (∏ p ∈ Γ, ∏ i ∈ p, (Real.exp (m i) + 1)) (ae_of_all _ fun w => ?_)
    simp_rw [norm_prod]
    exact Finset.prod_le_prod₀ (fun p _ => prod_nonneg fun _ _ => norm_nonneg _)
      (fun p _ => Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hb i w))
  have he := integral_prod_one_add_eq_labelledPartition ν base supp hne g hg hl ht
  rw [← partition_reindex] at he
  simp only [Real.exp_sum, g, add_sub_cancel] at he ⊢
  exact he

/-- For log weights supported on possibly overlapping sets of product
noise variables, the exact integral has a nonlinear correction with
quadratic site cost. The same envelope applies at every point of the
open domain. All terms including constants are retained. -/
theorem integrate (base : H) (hne : ∀ i, (supp i).Nonempty)
    (W : Finset X → ℝ) (hw : ∀ S, 1 ≤ W S)
    (hu : ∀ S T, ¬Disjoint S T → W (S ∪ T) ≤ W S * W T)
    {σ δ : ℝ} (hσ : 0 < σ) (hδ : 0 ≤ δ) (hsmall : 3 * δ ≤ σ) (hm : ∀ i, 0 ≤ m i)
    (hit : ∀ z, ∑ i : V with z ∈ supp i, W (supp i) * m i * Real.exp (σ * (supp i).card) ≤ δ)
    (ho : IsOpen s) (hr : 0 < R)
    (hν : ∀ i, ∀ y ∈ s, Measurable fun w => F i w y)
    (hlocal : ∀ i, ∀ y ∈ s, ∀ u v, (∀ z ∈ supp i, u z = v z) → F i u y = F i v y)
    (hd : ∀ i w, ∀ y ∈ s, ContDiffAt ℝ n (F i w) y)
    (hmass : ∀ i w, ∀ y ∈ s, taylorSize n R (F i w) y ≤ m i) :
    let P := Measure.pi fun _ : X => ν
    let C := connectedPlaquettes (reads supp)
    (∀ z, ∑ S ∈ C with z ∈ plaquetteSupport (reads supp) S,
      W (plaquetteSupport (reads supp) S) * remainder supp m S ≤ 3 * δ / σ * δ) ∧
    ∀ y ∈ s, (0 < ∫ w, Real.exp (∑ i, F i w y) ∂P) ∧
      Real.log (∫ w, Real.exp (∑ i, F i w y) ∂P) =
        (∑ i, mean P F i y) + ∑ S ∈ C, nonlinear supp P F S y ∧
      ∀ S, ContDiffAt ℝ n (nonlinear supp P F S) y ∧
        taylorSize n R (nonlinear supp P F S) y ≤ remainder supp m S := by
  obtain ⟨hk,_,hb⟩ := nonlinear_hit supp W hw hu hne hσ hδ hsmall hm hit
  let P := Measure.pi fun _ : X => ν
  refine ⟨hb, fun y hy => ?_⟩
  have hval (i w) : |F i w y| ≤ m i := by
    rw [← Real.norm_eq_abs]
    exact (value_le_taylorSize hr.le _ _ _).trans (hmass i w y hy)
  have he := integral_eq supp ν F base hne (fun i => hν i y hy) (fun i => hlocal i y hy) hval
  obtain ⟨hp,hs⟩ := nonlinear_bound supp P F ho hy hr hν hd hmass hk
  exact ⟨he.symm ▸ hp univ, congrArg Real.log he |>.trans (reconstruction supp P F hp), hs⟩

end Packet

end Mettapedia.Combinatorics.PolymerGas
