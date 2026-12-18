import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic

/-!
# Majorizing a cost by a function with bounded second differences

A convex extension of a first jet can be written as the supremum of
the affine minorants of its upper Taylor quadratics. This is the dual
description of the convex envelope in Azagra, Le Gruyer and Mudarra,
arXiv:1706.02235, Theorem 2.4. Combining two admissible planes gives
a dimension-independent upper bound on the second difference.

For a cost known to be strongly convex on a compact convex subset,
we also need the extension to dominate the cost outside that subset.
A squared distance term enforces this without changing the original
values on the subset. The result gives a positive splitting of a Gibbs weight.
-/

set_option autoImplicit false
noncomputable section
open Set
open scoped RealInnerProductSpace

namespace Mettapedia.Analysis.ConvexMajorant

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} {f : E → ℝ} {v : E → E} {L : ℝ}

/-- The convex Whitney inequality for a jet of values and gradients. -/
def Compatible (K : Set E) (f : E → ℝ) (v : E → E) (L : ℝ) : Prop :=
  ∀ x ∈ K, ∀ y ∈ K, f y + ⟪v y, x-y⟫ + ‖v y-v x‖^2 / (2*L) ≤ f x

/-- An affine plane with slope p and intercept a lies under each upper
Taylor quadratic. The inequality is evaluated at the base of the jet
after maximizing the difference of the plane and the quadratic. -/
def Admissible (K : Set E) (f : E → ℝ) (v : E → E) (L : ℝ) (p : E) (a : ℝ) : Prop :=
  ∀ y ∈ K, a + ⟪p,y⟫ + ‖p-v y‖^2 / (2*L) ≤ f y

def values (K : Set E) (f : E → ℝ) (v : E → E) (L : ℝ) (x : E) : Set ℝ :=
  {b | ∃ p a, Admissible K f v L p a ∧ b = a + ⟪p,x⟫}

/-- The affine envelope on the whole space. -/
def envelope (K : Set E) (f : E → ℝ) (v : E → E) (L : ℝ) (x : E) : ℝ :=
  sSup (values K f v L x)

private lemma young (hL : 0 < L) (p x : E) :
    ⟪p,x⟫ ≤ ‖p‖^2 / (2*L) + (L/2) * ‖x‖^2 := by
  have h := sq_nonneg ‖p - L • x‖
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos hL] at h
  field_simp
  nlinarith only [h]

private lemma tangent (h : Compatible K f v L) {y : E} (hy : y ∈ K) (x : E) :
    f y + ⟪v y,x-y⟫ ∈ values K f v L x := by
  refine ⟨v y, f y - ⟪v y,y⟫, ?_, ?_⟩
  · intro z hz
    have hz' := h z hz y hy
    rw [inner_sub_right] at hz'
    linarith
  · rw [inner_sub_right]
    ring

private lemma below (hL : 0 < L) {y : E} (hy : y ∈ K) (x : E) :
    ∀ b ∈ values K f v L x, b ≤ f y + ⟪v y,x-y⟫ + L/2*‖x-y‖^2 := by
  rintro _ ⟨p,a,h,rfl⟩
  have h' := young hL (p-v y) (x-y)
  rw [inner_sub_left, inner_sub_right p] at h'
  linarith only [h y hy,h']

private lemma bounded (hL : 0 < L) (hne : K.Nonempty) (x : E) :
    BddAbove (values K f v L x) := by
  obtain ⟨y,hy⟩ := hne
  exact ⟨_, fun _ hb => below hL hy x _ hb⟩

private lemma mem_le (hL : 0 < L) (hne : K.Nonempty) {x : E} {b : ℝ}
    (hb : b ∈ values K f v L x) : b ≤ envelope K f v L x :=
  le_csSup (bounded hL hne x) hb

/-- Quadratic contact on the prescribed subset. -/
theorem contact (hL : 0 < L) (h : Compatible K f v L)
    {y : E} (hy : y ∈ K) (x : E) :
    f y + ⟪v y,x-y⟫ ≤ envelope K f v L x ∧
    envelope K f v L x ≤ f y + ⟪v y,x-y⟫ + L/2*‖x-y‖^2 :=
  ⟨mem_le hL ⟨y,hy⟩ (tangent h hy x), csSup_le ⟨_,tangent h hy x⟩ (below hL hy x)⟩

theorem agrees (hL : 0 < L) (h : Compatible K f v L) {x : E} (hx : x ∈ K) :
    envelope K f v L x = f x := by
  obtain ⟨hl,hu⟩ := contact hL h hx x
  exact le_antisymm (by simpa using hu) (by simpa using hl)

private lemma combine {p q : E} {a b : ℝ}
    (hp : Admissible K f v L p a) (hq : Admissible K f v L q b) :
    Admissible K f v L ((1/2 : ℝ) • (p+q)) ((a+b)/2 + ‖p-q‖^2/(8*L)) := by
  intro y hy
  rw [real_inner_smul_left, inner_add_left,
    show (1/2 : ℝ) • (p+q) - v y = (1/2 : ℝ) • ((p-v y)+(q-v y)) by module,
    norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1/2)]
  have he := parallelogram_law_with_norm ℝ (p-v y) (q-v y)
  rw [sub_sub_sub_cancel_right] at he
  rw [mul_pow, show ‖p-v y+(q-v y)‖^2 =
    2*(‖p-v y‖^2+‖q-v y‖^2)-‖p-q‖^2 by linarith only [he]]
  have h₁ := hp y hy
  have h₂ := hq y hy
  simp only [div_eq_mul_inv, mul_inv] at h₁ h₂ ⊢
  norm_num at h₁ h₂ ⊢
  linarith only [h₁,h₂]

/-- The upper curvature bound follows by combining planes supporting
the two endpoints. Neither supremum has to be attained. -/
theorem envelope_second (hL : 0 < L) (hne : K.Nonempty)
    (h : Compatible K f v L) (x u : E) :
    0 ≤ envelope K f v L (x+u) + envelope K f v L (x-u) - 2*envelope K f v L x ∧
    envelope K f v L (x+u) + envelope K f v L (x-u) - 2*envelope K f v L x ≤ L*‖u‖^2 := by
  obtain ⟨y,hy⟩ := hne
  have hn : ∀ z, (values K f v L z).Nonempty := fun z => ⟨_, tangent h hy z⟩
  have hnK : K.Nonempty := ⟨y,hy⟩
  constructor
  · rw [sub_nonneg, mul_comm, ← le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    apply csSup_le (hn x)
    rintro _ ⟨p,a,hp,rfl⟩
    have hu (z : E) : a + ⟪p,z⟫ ≤ envelope K f v L z :=
      mem_le hL hnK ⟨p,a,hp,rfl⟩
    have ha := hu (x+u)
    have hb := hu (x-u)
    rw [inner_add_right] at ha
    rw [inner_sub_right] at hb
    linarith only [ha,hb]
  · rw [sub_le_iff_le_add, ← le_sub_iff_add_le]
    apply csSup_le (hn (x+u))
    rintro _ ⟨p,a,hp,rfl⟩
    rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le]
    apply csSup_le (hn (x-u))
    rintro _ ⟨q,b,hq,rfl⟩
    have he : (a+b)/2 + ‖p-q‖^2/(8*L) + ⟪(1/2 : ℝ) • (p+q),x⟫ ≤ envelope K f v L x :=
      mem_le hL hnK ⟨_,_,combine hp hq,rfl⟩
    have hk := young (show 0 < 2*L by positivity) (p-q) u
    rw [real_inner_smul_left, inner_add_left] at he
    rw [inner_sub_left] at hk
    rw [inner_add_right, inner_sub_right]
    simp only [div_eq_mul_inv, mul_inv] at he hk
    norm_num at he hk
    linarith only [he,hk]

omit [InnerProductSpace ℝ E] in
private lemma dst {y : E} (hy : y ∈ K) (x : E) :
    Metric.infDist x K ^ 2 ≤ ‖x-y‖^2 := by
  rw [← dist_eq_norm_sub]
  exact pow_le_pow_left₀ Metric.infDist_nonneg (Metric.infDist_le_dist_of_mem hy) _

/-- Curvature interval of the squared distance penalty. -/
theorem penalty (hK : IsCompact K) (hc : Convex ℝ K) (hn : K.Nonempty) (x u : E) :
    0 ≤ Metric.infDist (x+u) K ^ 2 + Metric.infDist (x-u) K ^ 2 - 2*Metric.infDist x K ^ 2 ∧
    Metric.infDist (x+u) K ^ 2 + Metric.infDist (x-u) K ^ 2 - 2*Metric.infDist x K ^ 2 ≤
      2*‖u‖^2 := by
  constructor
  · obtain ⟨y,hy,ey⟩ := hK.exists_infDist_eq_dist hn (x+u)
    obtain ⟨z,hz,ez⟩ := hK.exists_infDist_eq_dist hn (x-u)
    rw [ey,ez,dist_eq_norm_sub,dist_eq_norm_sub]
    have h := dst (hc.midpoint_mem hy hz) x
    rw [midpoint_eq_smul_add,invOf_eq_inv,
      show x - (2 : ℝ)⁻¹ • (y+z) = (1/2 : ℝ) • ((x+u-y)+(x-u-z)) by module,
      norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0 : ℝ) < 1/2)] at h
    nlinarith only [h,parallelogram_law_with_norm ℝ (x+u-y) (x-u-z),
      sq_nonneg ‖(x+u-y)-(x-u-z)‖]
  · obtain ⟨y,hy,ey⟩ := hK.exists_infDist_eq_dist hn x
    rw [ey,dist_eq_norm_sub]
    have ha := dst hy (x+u)
    have hb := dst hy (x-u)
    rw [show x+u-y=x-y+u by abel] at ha
    rw [show x-u-y=x-y-u by abel] at hb
    linarith only [ha,hb,parallelogram_law_with_norm ℝ (x-y) u]

variable {m M : ℝ}

/-- The regular part of a cost after removing m times the squared
norm divided by four. -/
def shifted (m : ℝ) (f : E → ℝ) (x : E) := f x - m/4 * ‖x‖^2

def shiftedSlope (m : ℝ) (v : E → E) (x : E) := v x - (m/2) • x

private lemma shift_eq (x y : E) :
    shifted m f x - shifted m f y - ⟪shiftedSlope m v y, x-y⟫ =
      f x - f y - ⟪v y,x-y⟫ - m/4 * ‖x-y‖^2 := by
  unfold shifted shiftedSlope
  rw [inner_sub_left, real_inner_smul_left, inner_sub_right y,
    real_inner_self_eq_norm_sq, norm_sub_sq_real, real_inner_comm x y]
  ring

/-- Strong convexity and a Lipschitz bound on the gradients on K suffice
to construct the envelope of the shifted jet. -/
theorem compatible_shift (hm : 0 < m) (hmM : m ≤ M)
    (hl : ∀ x ∈ K, ∀ y ∈ K, f y + ⟪v y,x-y⟫ + m/2 * ‖x-y‖^2 ≤ f x)
    (hv : ∀ x ∈ K, ∀ y ∈ K, ‖v x-v y‖ ≤ M*‖x-y‖) :
    Compatible K (shifted m f) (shiftedSlope m v) (8*M^2/m) := by
  have hM := hm.trans_le hmM
  intro x hx y hy
  have hb : ‖shiftedSlope m v y - shiftedSlope m v x‖ ≤ 2*M*‖x-y‖ := by
    rw [norm_sub_rev]
    unfold shiftedSlope
    rw [sub_sub_sub_comm, ← smul_sub]
    apply (norm_sub_le _ _).trans
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hm)]
    nlinarith only [hv x hx y hy, mul_le_mul_of_nonneg_right hmM (norm_nonneg (x-y)),
      mul_nonneg hm.le (norm_nonneg (x-y))]
  have hh : ‖shiftedSlope m v y - shiftedSlope m v x‖^2 / (2*(8*M^2/m)) ≤
      m/4*‖x-y‖^2 := by
    apply (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hb 2)
      (by positivity : 0 ≤ 2*(8*M^2/m))).trans
    exact le_of_eq (by field_simp; ring)
  linarith only [hl x hx y hy, shift_eq (m := m) (f := f) (v := v) x y, hh]

/-- The extension is defined everywhere, including at a lower-dimensional
prescribed set. -/
def extend (K : Set E) (m M : ℝ) (f : E → ℝ) (v : E → E) (x : E) : ℝ :=
  envelope K (shifted m f) (shiftedSlope m v) (8*M^2/m) x +
    M * Metric.infDist x K ^ 2 + m/4 * ‖x‖^2

/-- Agreement and both global tangent inequalities. -/
theorem extend_contact (hm : 0 < m) (hmM : m ≤ M)
    (h : Compatible K (shifted m f) (shiftedSlope m v) (8*M^2/m))
    {y : E} (hy : y ∈ K) (x : E) :
    f y + ⟪v y,x-y⟫ + m/4*‖x-y‖^2 + M * Metric.infDist x K ^ 2 ≤ extend K m M f v x ∧
    extend K m M f v x ≤ f y + ⟪v y,x-y⟫ + (8*M^2/m/2 + m/4 + M)*‖x-y‖^2 := by
  have hM := hm.trans_le hmM
  have hk := shift_eq (m := m) (f := f) (v := v) x y
  obtain ⟨hl,hu⟩ := contact (by positivity : 0 < 8*M^2/m) h hy x
  unfold shifted at hl hu hk
  unfold extend shifted
  constructor
  · linarith only [hl,hk]
  · linarith only [hu,hk,mul_le_mul_of_nonneg_left (dst hy x) hM.le]

theorem extend_eq (hm : 0 < m) (hmM : m ≤ M)
    (h : Compatible K (shifted m f) (shiftedSlope m v) (8*M^2/m))
    {x : E} (hx : x ∈ K) : extend K m M f v x = f x := by
  have hM := hm.trans_le hmM
  unfold extend
  rw [agrees (by positivity : 0 < 8*M^2/m) h hx, Metric.infDist_zero_of_mem hx]
  simp [shifted]

/-- Dominance requires only upper Taylor control to the point in question. -/
theorem majorizes (hm : 0 < m) (hmM : m ≤ M) (hK : IsCompact K) (hne : K.Nonempty)
    (h : Compatible K (shifted m f) (shiftedSlope m v) (8*M^2/m))
    {x : E} (hu : ∀ y ∈ K, f x ≤ f y + ⟪v y,x-y⟫ + M/2*‖x-y‖^2) :
    f x ≤ extend K m M f v x := by
  obtain ⟨y,hy,ey⟩ := hK.exists_infDist_eq_dist hne x
  have hl := (extend_contact hm hmM h hy x).1
  rw [ey,dist_eq_norm_sub] at hl
  have hM := hm.trans_le hmM
  linarith only [hu y hy,hl,mul_nonneg hm.le (sq_nonneg ‖x-y‖),
    mul_nonneg hM.le (sq_nonneg ‖x-y‖)]

/-- Dimension-independent global curvature interval in second differences. -/
theorem extend_second (hm : 0 < m) (hmM : m ≤ M) (hK : IsCompact K)
    (hc : Convex ℝ K) (hne : K.Nonempty)
    (h : Compatible K (shifted m f) (shiftedSlope m v) (8*M^2/m))
    (x u : E) :
    let F := extend K m M f v
    m/2 * ‖u‖^2 ≤ F (x+u) + F (x-u) - 2*F x ∧
    F (x+u) + F (x-u) - 2*F x ≤ 11*M^2/m * ‖u‖^2 := by
  have hM := hm.trans_le hmM
  obtain ⟨hl,hu⟩ := envelope_second (by positivity : 0 < 8*M^2/m) hne h x u
  obtain ⟨hdl,hdu⟩ := penalty hK hc hne x u
  have hp := congrArg (fun r : ℝ => m*r) (parallelogram_law_with_norm ℝ x u)
  have he : 8*M^2/m + 2*M + m/2 ≤ 11*M^2/m := by
    field_simp
    nlinarith
  dsimp only [extend] at *
  constructor
  · linarith only [hl,hp,mul_nonneg hM.le hdl]
  · apply le_trans _ (mul_le_mul_of_nonneg_right he (sq_nonneg ‖u‖))
    linarith only [hu,hp,mul_le_mul_of_nonneg_left hdu hM.le]

/-- For any nonnegative scaling and two samples, the extended weight
can be used as the regular part of their product. The positive remainder
vanishes on pairs from K. The curvature bounds concern the cost before
scaling. -/
theorem split {D : Set E} (hm : 0 < m) (hmM : m ≤ M)
    (hK : IsCompact K) (hc : Convex ℝ K) (hne : K.Nonempty)
    (hl : ∀ x ∈ K, ∀ y ∈ K, f y + ⟪v y,x-y⟫ + m/2 * ‖x-y‖^2 ≤ f x)
    (hv : ∀ x ∈ K, ∀ y ∈ K, ‖v x-v y‖ ≤ M*‖x-y‖)
    (hu : ∀ x ∈ D, ∀ y ∈ K, f x ≤ f y + ⟪v y,x-y⟫ + M/2*‖x-y‖^2) :
    let F := extend K m M f v
    (∀ x u, m/2 * ‖u‖^2 ≤ F (x+u) + F (x-u) - 2*F x ∧
        F (x+u) + F (x-u) - 2*F x ≤ 11*M^2/m * ‖u‖^2) ∧
    ∀ r : ℝ, 0 ≤ r →
      let w := fun (g : E → ℝ) (x y : E) => Real.exp (-r*g x) * Real.exp (-r*g y)
      (∀ x ∈ D, ∀ y ∈ D, 0 ≤ w f x y - w F x y) ∧
      (∀ x ∈ K, ∀ y ∈ K, w f x y - w F x y = 0) := by
  have h := compatible_shift hm hmM hl hv
  refine ⟨extend_second hm hmM hK hc hne h, ?_⟩
  intro r hr
  constructor
  · intro x hx y hy
    have hex (z : E) (hz : z ∈ D) :
        Real.exp (-r * extend K m M f v z) ≤ Real.exp (-r * f z) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
        (majorizes hm hmM hK hne h (hu z hz)) (neg_nonpos.mpr hr))
    exact sub_nonneg.mpr (mul_le_mul (hex x hx) (hex y hy) (Real.exp_pos _).le (Real.exp_pos _).le)
  · intro x hx y hy
    dsimp
    rw [extend_eq hm hmM h hx, extend_eq hm hmM h hy, sub_self]

end Mettapedia.Analysis.ConvexMajorant
