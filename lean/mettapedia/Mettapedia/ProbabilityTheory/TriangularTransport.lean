import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Triangular maps on finite products

Given lower ranks, the maps at the next rank preserve the individual
measures. Applying the layers from highest rank to lowest gives a map
preserving the entire product. The measures can have infinite total
mass and the maps need not be invertible.
-/

open MeasureTheory
open scoped Classical
noncomputable section
namespace Mettapedia.ProbabilityTheory

variable {ι X : Type*} [Fintype ι] [MeasurableSpace X]

theorem measurePreserving_triangular (μ : ι → Measure X) [∀ i, SigmaFinite (μ i)]
    (rank : ι → ℕ) (f : ι → (ι → X) → X → X)
    (meas : ∀ i, Measurable fun p : (ι → X) × X => f i p.1 p.2)
    (past : ∀ i x y, (∀ j, rank j < rank i → x j = y j) → f i x = f i y)
    (one : ∀ i x, MeasurePreserving (f i x) (μ i) (μ i)) :
    MeasurePreserving (fun x i => f i x (x i)) (Measure.pi μ) (Measure.pi μ) := by
  let layer (n : ℕ) (x : ι → X) (i : ι) := if rank i = n then f i x (x i) else x i
  have step (n : ℕ) : MeasurePreserving (layer n) (Measure.pi μ) (Measure.pi μ) := by
    let P (i : ι) := rank i ≠ n
    let J := {i : ι // ¬ P i}
    let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => X) P
    have pe := measurePreserving_piEquivPiSubtypeProd (fun i => μ i) P
    let a : Measure (Subtype P → X) := Measure.pi fun i => μ i.val
    let b : Measure (J → X) := Measure.pi fun i => μ i.val
    change MeasurePreserving e (Measure.pi μ) (a.prod b) at pe
    let act (x : Subtype P → X) (y : J → X) (j : J) := f j.val (e.symm (x,y)) (y j)
    have hm : Measurable (Function.uncurry act) := by
      exact measurable_pi_lambda _ fun j =>
        (meas j.val).comp (e.symm.measurable.prodMk ((measurable_pi_apply j).comp measurable_snd))
    have both : MeasurePreserving (fun p => (p.1, act p.1 p.2)) (a.prod b) (a.prod b) := by
      refine (MeasurePreserving.id a).skew_product hm (Filter.Eventually.of_forall ?_)
      intro x
      by_cases h : Nonempty (J → X)
      · obtain ⟨y₀⟩ := h
        have ha : act x = fun y j => f j.val (e.symm (x,y₀)) (y j) := by
          funext y j
          refine congrFun (past _ _ _ ?_) _
          intro i hi
          have hp : P i := by
            have h' : rank j.val = n := not_not.mp j.property
            exact ne_of_lt (hi.trans_eq h')
          exact (congrArg (fun q => q.1 ⟨i,hp⟩) (e.apply_symm_apply (x,y))).trans
            (congrArg (fun q => q.1 ⟨i,hp⟩) (e.apply_symm_apply (x,y₀))).symm
        rw [ha]
        exact (measurePreserving_pi (fun j : J => μ j.val) (fun j : J => μ j.val)
          (fun j => one j.val (e.symm (x,y₀)))).map_eq
      · have : act x = id := funext fun y => (h ⟨y⟩).elim
        rw [this, Measure.map_id]
    have he : layer n = e.symm ∘ (fun p => (p.1, act p.1 p.2)) ∘ e := by
      funext x
      apply e.injective
      simp only [Function.comp_apply, MeasurableEquiv.apply_symm_apply]
      apply Prod.ext
      · funext i
        exact ite_eq_right i.property
      · funext i
        change layer n x i.val = f i.val (e.symm (e x)) (x i.val)
        rw [MeasurableEquiv.symm_apply_apply]
        exact ite_eq_left (not_not.mp i.property)
    rw [he]
    exact (pe.symm e).comp (both.comp pe)
  let rest (n : ℕ) (x : ι → X) (i : ι) := if n ≤ rank i then f i x (x i) else x i
  have post (n : ℕ) : MeasurePreserving (rest n) (Measure.pi μ) (Measure.pi μ) →
      ∀ k ≤ n, MeasurePreserving (rest k) (Measure.pi μ) (Measure.pi μ) := by
    induction n with
    | zero => intro h k hk; rwa [Nat.eq_zero_of_le_zero hk]
    | succ n ih =>
      intro h k hk
      rcases eq_or_lt_of_le hk with rfl|hl
      · exact h
      have hh : rest n = layer n ∘ rest (n+1) := by
        funext x i
        by_cases hi : rank i = n
        · have hf : f i (rest (n+1) x) = f i x := by
            apply past
            intro j hj
            exact ite_eq_right (by omega)
          simp only [Function.comp_apply, layer, hi, ite_true, hf]
          simp [rest, hi]
        · simp only [Function.comp_apply, layer, ite_eq_right hi, rest,
            show (n ≤ rank i) ↔ (n+1 ≤ rank i) by omega]
      exact ih (hh.symm ▸ (step n).comp h) k (Nat.le_of_lt_succ hl)
  let N := Finset.univ.sup rank
  have he : rest (N+1) = id := by
    funext x i
    have hi : rank i ≤ N := Finset.le_sup (f := rank) (Finset.mem_univ i)
    exact ite_eq_right (by omega)
  simpa only [rest, Nat.zero_le, ite_true] using
    post (N+1) (by rw [he]; exact MeasurePreserving.id _) 0 (Nat.zero_le _)

/-- Normalization of a joint density evaluated on predictable
discrepancies. Only the single-coordinate densities must be normalized.
In particular the reference product may be Lebesgue measure. -/
theorem triangular_density (μ : ι → Measure X) [∀ i, SigmaFinite (μ i)]
    (rank : ι → ℕ) (f : ι → (ι → X) → X → X)
    (meas : ∀ i, Measurable fun p : (ι → X) × X => f i p.1 p.2)
    (past : ∀ i x y, (∀ j, rank j < rank i → x j = y j) → f i x = f i y)
    (one : ∀ i x, MeasurePreserving (f i x) (μ i) (μ i))
    (p : ι → X → ℝ) (hp : ∀ i, Measurable (p i)) (hn : ∀ i u, 0 ≤ p i u)
    (mass : ∀ i, (∫ u, p i u ∂μ i) = 1) :
    (∫⁻ x, ENNReal.ofReal (∏ i, p i (f i x (x i))) ∂Measure.pi μ) = 1 := by
  have hi (i : ι) : Integrable (p i) (μ i) := by
    exact .of_integral_ne_zero ((mass i).symm ▸ one_ne_zero)
  have he : Measurable (fun x : ι → X => ENNReal.ofReal (∏ i, p i (x i))) :=
    (Finset.measurable_fun_prod _ fun i _ => (hp i).comp (measurable_pi_apply i)).ennreal_ofReal
  refine ((measurePreserving_triangular μ rank f meas past one).lintegral_comp he).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod hi)
    (Filter.Eventually.of_forall fun x => Finset.prod_nonneg fun i _ => hn i (x i)),
    integral_fintype_prod_eq_prod]
  simp [mass]

end Mettapedia.ProbabilityTheory
