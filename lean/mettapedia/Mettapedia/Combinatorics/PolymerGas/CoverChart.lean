import Mettapedia.Combinatorics.PolymerGas.CoverIntegration

/-!
# Local test coordinates for nonlinear packet terms

Both the field coordinates and the reference noise can change between
terms. Within each joint integral the same change of noise variables
must serve all participating factors. No derivative of the change of
noise variables is required.
-/

noncomputable section
set_option autoImplicit false

open Filter Finset MeasureTheory Mettapedia.Analysis Topology
open scoped Classical

namespace Mettapedia.Combinatorics.PolymerGas.Packet

variable {V X Θ Ω Λ : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace Ω] [MeasurableSpace Λ]
    (supp : V → Finset X) {μ : Measure Ω} {ν : Measure Λ}
    (f : V → Ω → Θ → ℝ)

open SubsetExpansion

/-- The transformation may vary between packets because their
activities occur as products of integrals. -/
theorem nonlinear_transport {E : Type*} (g : V → Λ → E → ℝ)
    (S : Finset (Label supp)) (x : Θ) (y : E)
    (hm : ∀ i ∈ S.biUnion Subtype.val, Measurable fun w => f i w x)
    (ht : ∀ p ∈ S, ∃ T : Λ → Ω, MeasurePreserving T ν μ ∧
      ∀ᵐ w ∂ν, ∀ i ∈ p.val, f i (T w) x = g i w y) :
    nonlinear supp μ f S x = nonlinear supp ν g S y := by
  have aux {T : Λ → Ω} (h : MeasurePreserving T ν μ) {a : Ω → ℝ} {b : Λ → ℝ}
      (ha : Measurable a) (he : ∀ᵐ w ∂ν, a (T w) = b w) :
      ∫ w, a w ∂μ = ∫ w, b w ∂ν := by
    rw [← h.map_eq, integral_map h.measurable.aemeasurable ha.aestronglyMeasurable]
    exact integral_congr_ae he
  unfold nonlinear
  congr 1
  · apply coefficient_eq_of_subset
    intro U hu
    apply congrArg Real.log
    apply partitionFunction_congr
    intro p hp
    have h := hu (mem_inter.mp hp).2
    obtain ⟨T,hT,he⟩ := ht p h
    apply aux hT
    · exact Finset.measurable_prod _ fun i hi =>
        (hm i (mem_biUnion.mpr ⟨p,h,hi⟩)).exp.sub measurable_const
    · filter_upwards [he] with w hw
      exact prod_congr rfl fun i hi => by rw [hw i hi]
  · apply sum_congr rfl
    intro p _
    by_cases h : S = {p}
    · have hp : p ∈ S := by simp [h]
      obtain ⟨T,hT,he⟩ := ht p hp
      simp only [h, ite_true, linear, total]
      congr 1
      apply sum_congr rfl
      intro i hi
      exact aux hT (hm i (mem_biUnion.mpr ⟨p,hp,hi⟩)) (he.mono fun _ hw => hw i hi)
    simp [h]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [IsProbabilityMeasure ν] {m : V → ℝ} {R : ℝ} {n : ℕ} {a : Label supp → ℝ}
    {s : Set E} {x : E}

/-- A chart need only represent the participating labels. In
particular its radius can depend on their total spatial extent.
The envelope is shared by all such charts. -/
theorem nonlinear_chart (S : Finset (Label supp)) (e : E → Θ) (g : V → Λ → E → ℝ)
    (hs : IsOpen s) (hx : x ∈ s) (hR : 0 < R) (hm : ∀ i, 0 ≤ m i)
    (hk : KoteckyPreissCondition (plaquetteGraph (reads supp))
      (fun p => ((-budget supp m p : ℝ) : ℂ)) a)
    (hM : ∀ i ∈ S.biUnion Subtype.val, ∀ y ∈ s, Measurable fun w => f i w (e y))
    (ht : ∀ y ∈ s, ∀ p ∈ S, ∃ T : Λ → Ω, MeasurePreserving T ν μ ∧
      ∀ᵐ w ∂ν, ∀ i ∈ p.val, f i (T w) (e y) = g i w y)
    (hg : ∀ i ∈ S.biUnion Subtype.val, ∀ y ∈ s,
      (Measurable fun w => g i w y) ∧
        ∀ w, ContDiffAt ℝ n (g i w) y ∧ taylorSize n R (g i w) y ≤ m i) :
    ContDiffAt ℝ n (nonlinear supp μ f S ∘ e) x ∧
      taylorSize n R (nonlinear supp μ f S ∘ e) x ≤ remainder supp m S := by
  let J := S.biUnion Subtype.val
  let h := fun i w y => if i ∈ J then g i w y else 0
  have he : nonlinear supp μ f S ∘ e =ᶠ[𝓝 x] nonlinear supp ν h S := by
    filter_upwards [hs.eventually_mem hx] with y hy
    refine nonlinear_transport supp f h S (e y) y (fun i hi => hM i hi y hy) ?_
    intro p hp
    obtain ⟨T,hT,ht'⟩ := ht y hy p hp
    refine ⟨T,hT,ht'.mono fun w hw i hi => ?_⟩
    exact (hw i hi).trans (ite_eq_left (show i ∈ J from mem_biUnion.mpr ⟨p,hp,hi⟩)).symm
  have h₁ (i) (y) (hy : y ∈ s) : Measurable fun w => h i w y := by
    by_cases hi : i ∈ J
    · simpa only [h,hi,ite_true] using (hg i hi y hy).1
    simpa only [h,hi,ite_false] using (measurable_const (a := (0:ℝ)) :
      Measurable fun _ : Λ => (0:ℝ))
  have h₂ (i w y) (hy : y ∈ s) :
      ContDiffAt ℝ n (h i w) y ∧ taylorSize n R (h i w) y ≤ m i := by
    by_cases hi : i ∈ J
    · simpa only [h,hi,ite_true] using (hg i hi y hy).2 w
    simp only [h,hi,ite_false]
    exact ⟨contDiffAt_const, by simpa [taylorSize,taylorCost,iteratedFDeriv_fun_zero] using hm i⟩
  obtain ⟨hd,hb⟩ := (nonlinear_bound supp ν h hs hx hR h₁
    (fun i w y hy => (h₂ i w y hy).1) (fun i w y hy => (h₂ i w y hy).2) hk).2 S
  refine ⟨hd.congr_of_eventuallyEq he, le_trans ?_ hb⟩
  unfold taylorSize taylorCost
  refine le_of_eq (sum_congr rfl fun k _ => ?_)
  dsimp only
  rw [(he.iteratedFDeriv ℝ k).eq_of_nhds]

variable [Fintype X] {H : Type*} [MeasurableSpace H] (ρ : Measure H) [IsProbabilityMeasure ρ]

/-- Pointwise reconstruction before choosing any field chart. -/
theorem integrate_point (F : V → (X → H) → Θ → ℝ) (base : H) (z : Θ)
    (hne : ∀ i, (supp i).Nonempty)
    (hk : KoteckyPreissCondition (plaquetteGraph (reads supp))
      (fun p => ((-budget supp m p : ℝ) : ℂ)) a)
    (hν : ∀ i, Measurable fun w => F i w z)
    (hlocal : ∀ i u v, (∀ y ∈ supp i, u y = v y) → F i u z = F i v z)
    (hval : ∀ i w, |F i w z| ≤ m i) :
    let P := Measure.pi fun _ : X => ρ
    (0 < ∫ w, Real.exp (∑ i, F i w z) ∂P) ∧
      Real.log (∫ w, Real.exp (∑ i, F i w z) ∂P) =
        (∑ i, mean P F i z) +
          ∑ S ∈ connectedPlaquettes (reads supp), nonlinear supp P F S z ∧
      ∀ S, |nonlinear supp P F S z| ≤ remainder supp m S := by
  let P := Measure.pi fun _ : X => ρ
  let G := fun i w (_ : ℝ) => F i w z
  have hb (i w) (x : ℝ) (_ : x ∈ Set.univ) : taylorSize 0 1 (G i w) x ≤ m i := by
    simpa [taylorSize,taylorCost,norm_iteratedFDeriv_zero,G,Real.norm_eq_abs] using hval i w
  have he := integral_eq supp ρ F base hne hν hlocal hval
  obtain ⟨hp,hs⟩ := nonlinear_bound supp P G isOpen_univ (Set.mem_univ (0:ℝ)) zero_lt_one
    (fun i _ _ => hν i) (fun _ _ _ _ => contDiffAt_const) hb hk
  refine ⟨he.symm ▸ hp univ, (congrArg Real.log he).trans (reconstruction supp P F hp), ?_⟩
  intro S
  exact (Real.norm_eq_abs _).symm.le.trans
    ((value_le_taylorSize zero_le_one 0 (nonlinear supp P G S) 0).trans (hs S).2)

end Mettapedia.Combinatorics.PolymerGas.Packet
