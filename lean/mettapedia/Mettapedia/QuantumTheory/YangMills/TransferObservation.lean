import Mettapedia.Analysis.ReflectedObservation
import Mettapedia.QuantumTheory.YangMills.CompactTransferGap

/-!
# A single separation test on measured transfer slabs

Work on the mean-zero spaces with one transfer step in block units.
If a later fine state can be predicted from its observation slab
with the stated pairing error, the same observation on two reflected
slabs detects every slowest mode. The predictor bound and the Markov
factorization for the physical law are analytic inputs.
-/

set_option autoImplicit false
noncomputable section

open scoped RealInnerProductSpace
open ContinuousLinearMap Filter Topology
open Mettapedia.Analysis.ReflectedObservation

namespace Mettapedia.QuantumTheory.YangMills.CompactTransferGap

namespace TransferObservation

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace E] [CompleteSpace F]
    {T : E →L[ℝ] E} {R : E →L[ℝ] F} {q : ℝ} {k : ℕ}

/-- The vector w can be the conditional mean of the translated
slice state on the same measurement slab. -/
def Predicts (T : E →L[ℝ] E) (R : E →L[ℝ] F) (k : ℕ) (q : ℝ) : Prop :=
  ∀ (u : ℝ) (x : E), q ≤ u → T x = u • x →
    ∃ w : F, ‖w‖ ≤ ‖x‖ ∧
        ⟪(T ^ k) x, x⟫ - ⟪R x, w⟫ ≤ q ^ k / 2 * ‖x‖ ^ 2

lemma upper (hR : ‖R‖ ≤ 1) (d : ℕ) :
    ‖observed R T d‖ ≤ ‖T‖ ^ d := by
  rcases subsingleton_or_nontrivial E with h | h
  · have he : observed R T d = 0 := by
      ext y
      simp only [observed, comp_apply, zero_apply]
      rw [Subsingleton.elim ((T ^ d) (adjoint R y)) 0, map_zero]
    rw [he, norm_zero]
    positivity
  refine (opNorm_comp_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hR).trans ?_)
  refine (opNorm_comp_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) ?_).trans (norm_pow_le T d))
  rwa [LinearIsometryEquiv.norm_map]

lemma lower (hc : IsCompactOperator T) (ht : T.IsPositive)
    (hq : 0 < q) (hlarge : q ≤ ‖T‖) (hp : Predicts T R k q) (d : ℕ) :
    ‖T‖ ^ (d + 2*k) / 4 ≤ ‖observed R T d‖ := by
  have hn := hq.trans_le hlarge
  obtain ⟨u, x, hx, he, hu⟩ :=
    CompactSpectral.exists_norm_eigenvector T hc ht.isSymmetric (norm_pos_iff.mp hn)
  have hu0 : 0 ≤ u := by
    have hh := ht.inner_nonneg_left x
    rw [he, real_inner_smul_left, real_inner_self_eq_norm_sq] at hh
    exact nonneg_of_mul_nonneg_left hh (pow_pos (norm_pos_iff.mpr hx) _)
  rw [abs_of_nonneg hu0] at hu
  subst u
  let V := ℝ ∙ x
  have hV : x ∈ V := Submodule.mem_span_singleton_self x
  have hTV (y : E) (hy : y ∈ V) : T y = ‖T‖ • y := by
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [map_smul, he, smul_comm]
  have hi (y : E) (hy : y ∈ V) : T y ∈ V := by
    rw [hTV y hy]
    exact V.smul_mem _ hy
  have hl : Lower T V ‖T‖ := by
    intro y hy
    rw [hTV y hy, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hc' : Function.Injective (R.toLinearMap.comp V.subtype) ∧
      Lower (observed R T d) (V.map R.toLinearMap) (‖T‖ ^ (d + 2*k) / 4) := by
    apply forward ht hi hl hn k d
    intro y hy
    obtain ⟨w, hw, herr⟩ := hp _ _ hlarge (hTV y hy)
    exact ⟨w, hw, herr.trans (by gcongr)⟩
  have hrx : R x ≠ 0 := by
    intro hz
    have hz' : R.toLinearMap.comp V.subtype ⟨x, hV⟩ = R.toLinearMap.comp V.subtype 0 :=
      hz.trans (map_zero _).symm
    exact hx (congrArg Subtype.val (hc'.1 hz'))
  have hx' : R x ∈ V.map R.toLinearMap := ⟨x, hV, rfl⟩
  exact (mul_le_mul_iff_left₀ (norm_pos_iff.mpr hrx)).mp
    ((hc'.2.norm hx').trans (le_opNorm _ _))


/-- For any threshold above the predictor error scale, the strict
transfer bound is equivalent to a strict bound at some finite gap
between two reflected observations. -/
theorem single_separation (hc : IsCompactOperator T) (ht : T.IsPositive)
    (hR : ‖R‖ ≤ 1) (hq : 0 < q) (hp : Predicts T R k q)
    {r : ℝ} (hr : q ≤ r) :
    ‖T‖ < r ↔ ∃ d : ℕ, 0 < d ∧ ‖observed R T d‖ < r ^ (d + 2*k) / 4 := by
  have hr0 := hq.trans_le hr
  constructor
  · intro hn
    have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one
      (div_nonneg (norm_nonneg T) hr0.le) ((div_lt_one hr0).mpr hn)
    obtain ⟨d, hd, he⟩ := ((eventually_gt_atTop (0 : ℕ)).and
      (hlim.eventually (gt_mem_nhds (show (0 : ℝ) < r ^ (2*k) / 4 by positivity)))).exists
    refine ⟨d, hd, (upper hR d).trans_lt ?_⟩
    change (‖T‖ / r) ^ d < r ^ (2*k) / 4 at he
    rw [div_pow, div_lt_iff₀ (pow_pos hr0 d)] at he
    rw [pow_add]
    linarith
  · rintro ⟨d, _, hd⟩
    by_contra! h
    have he := lower hc ht hq (hr.trans h) hp d
    exact (not_lt.mpr ((show r ^ (d + 2*k) / 4 ≤ ‖T‖ ^ (d + 2*k) / 4 by gcongr).trans he)) hd

end TransferObservation

end Mettapedia.QuantumTheory.YangMills.CompactTransferGap
