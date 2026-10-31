import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Smooth series on an open preconnected domain

Summable uniform bounds on every derivative are required only on the
stated domain. They give smoothness of the sum and termwise differentiation
there. A single point in the domain supplies the common summability anchor;
no bound outside the domain is assumed.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Filter
open scoped Topology ContDiff
namespace Mettapedia.Analysis.LocalSmoothSeries
universe u
variable {ι : Type*} {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma summable_at {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : ι → E → F} {v : ℕ → ι → ℝ} {s : Set E}
    (hv : ∀r,Summable (v r))
    (hb : ∀r i x,x∈s → ‖iteratedFDeriv ℝ r (f i) x‖≤v r i) {x : E} (hx : x∈s) :
    Summable (fun i=>f i x) :=by
  apply Summable.of_norm_bounded (hv 0)
  intro i
  simpa only [norm_iteratedFDeriv_zero] using hb 0 i x hx

theorem hasFDerivAt_tsum_on {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : ι → E → F} {v : ℕ → ι → ℝ} {s : Set E} {x₀ x : E}
    (hf : ∀i,ContDiff ℝ ∞ (f i)) (hs : IsOpen s) (hp : IsPreconnected s) (hx₀ : x₀∈s)
    (hv : ∀r,Summable (v r))
    (hb : ∀r i x,x∈s → ‖iteratedFDeriv ℝ r (f i) x‖≤v r i) (hx : x∈s) :
    HasFDerivAt (fun y=>∑'i,f i y) (∑'i,fderiv ℝ (f i) x) x :=by
  apply hasFDerivAt_tsum_of_isPreconnected (hv 1) hs hp
    (fun i x _=>((hf i).differentiable (by simp) x).hasFDerivAt) _ hx₀ (summable_at hv hb hx₀) hx
  intro i y hy
  simpa only [norm_iteratedFDeriv_one] using hb 1 i y hy

theorem contDiffOn_tsum_nat (N : ℕ) {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : ι → E → F} {v : ℕ → ι → ℝ} {s : Set E} {x₀ : E}
    (hf : ∀i,ContDiff ℝ ∞ (f i)) (hs : IsOpen s) (hp : IsPreconnected s) (hx₀ : x₀∈s)
    (hv : ∀r,Summable (v r))
    (hb : ∀r i x,x∈s → ‖iteratedFDeriv ℝ r (f i) x‖≤v r i) :
    ContDiffOn ℝ N (fun y=>∑'i,f i y) s :=by
  induction N generalizing F v with
  | zero=>
    simp only [Nat.cast_zero,contDiffOn_zero]
    apply continuousOn_tsum (fun i=>(hf i).continuous.continuousOn) (hv 0)
    intro i x hx
    simpa only [norm_iteratedFDeriv_zero] using hb 0 i x hx
  | succ N ih=>
    rw [show ((N+1:ℕ):ℕ∞ω)=(N:ℕ∞ω)+1 by simp,contDiffOn_succ_iff_fderiv_of_isOpen hs]
    refine ⟨fun x hx=>(hasFDerivAt_tsum_on hf hs hp hx₀ hv hb hx).differentiableAt.differentiableWithinAt,by simp,?_⟩
    have hfd (i : ι) : ContDiff ℝ ∞ (fderiv ℝ (f i)) :=(hf i).fderiv_right (by simp)
    have hbd (r : ℕ) (i : ι) (x : E) (hx : x∈s) :
        ‖iteratedFDeriv ℝ r (fderiv ℝ (f i)) x‖≤v (r+1) i :=by
      rw [norm_iteratedFDeriv_fderiv]
      exact hb (r+1) i x hx
    exact (ih (F:=E →L[ℝ] F) (v:=fun r=>v (r+1)) (hf:=hfd) (hv:=fun r=>hv (r+1)) (hb:=hbd)).congr
      (fun x hx=>(hasFDerivAt_tsum_on hf hs hp hx₀ hv hb hx).fderiv)

theorem contDiffOn_tsum {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : ι → E → F} {v : ℕ → ι → ℝ} {s : Set E} {x₀ : E}
    (hf : ∀i,ContDiff ℝ ∞ (f i)) (hs : IsOpen s) (hp : IsPreconnected s) (hx₀ : x₀∈s)
    (hv : ∀r,Summable (v r))
    (hb : ∀r i x,x∈s → ‖iteratedFDeriv ℝ r (f i) x‖≤v r i) :
    ContDiffOn ℝ ∞ (fun y=>∑'i,f i y) s :=
  contDiffOn_infty.mpr (fun N=>contDiffOn_tsum_nat N hf hs hp hx₀ hv hb)

theorem iteratedFDeriv_tsum_on (r : ℕ) {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : ι → E → F} {v : ℕ → ι → ℝ} {s : Set E} {x₀ x : E}
    (hf : ∀i,ContDiff ℝ ∞ (f i)) (hs : IsOpen s) (hp : IsPreconnected s) (hx₀ : x₀∈s)
    (hv : ∀r,Summable (v r))
    (hb : ∀r i x,x∈s → ‖iteratedFDeriv ℝ r (f i) x‖≤v r i) (hx : x∈s) :
    iteratedFDeriv ℝ r (fun y=>∑'i,f i y) x=∑'i,iteratedFDeriv ℝ r (f i) x :=by
  induction r generalizing F v with
  | zero=>
    simp_rw [iteratedFDeriv_zero_eq_comp]
    exact (continuousMultilinearCurryFin0 ℝ E F).symm.toContinuousLinearEquiv.map_tsum
  | succ r ih=>
    have hfd (i : ι) : ContDiff ℝ ∞ (fderiv ℝ (f i)) :=(hf i).fderiv_right (by simp)
    have hbd (k : ℕ) (i : ι) (y : E) (hy : y∈s) :
        ‖iteratedFDeriv ℝ k (fderiv ℝ (f i)) y‖≤v (k+1) i :=by
      rw [norm_iteratedFDeriv_fderiv]
      exact hb (k+1) i y hy
    have he : fderiv ℝ (fun y=>∑'i,f i y)=ᶠ[𝓝 x] (fun y=>∑'i,fderiv ℝ (f i) y) :=by
      filter_upwards [hs.mem_nhds hx] with y hy
      exact (hasFDerivAt_tsum_on hf hs hp hx₀ hv hb hy).fderiv
    rw [iteratedFDeriv_succ_eq_comp_right,Function.comp_apply,(he.iteratedFDeriv ℝ r).eq_of_nhds,
      ih (F:=E →L[ℝ] F) (v:=fun k=>v (k+1)) (hf:=hfd) (hv:=fun k=>hv (k+1)) (hb:=hbd)]
    have hm := (continuousMultilinearCurryRightEquiv' ℝ r E F).symm.toContinuousLinearEquiv.map_tsum
      (L:=.unconditional ι) (f:=fun i=>iteratedFDeriv ℝ r (fderiv ℝ (f i)) x)
    simp only [LinearIsometryEquiv.coe_toContinuousLinearEquiv] at hm
    rw [hm]
    apply tsum_congr
    intro i
    exact (iteratedFDeriv_succ_eq_comp_right (𝕜:=ℝ) (f:=f i)).symm

end Mettapedia.Analysis.LocalSmoothSeries
