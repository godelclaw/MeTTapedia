import Mettapedia.ProbabilityTheory.ConditionalMoments
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Group.Integral

/-!
# Loss of a signal under rotations of a probability density

If a middle density is dominated by the geometric mean of two others,
the squared difference between their predictions is controlled by their
conditional variances. We use short steps on a compact group and average
over all starting points. The resulting loss involves the square of the
number of steps, with no small ball volume factor.
-/

noncomputable section
set_option autoImplicit false

open MeasureTheory Finset

namespace Mettapedia.ProbabilityTheory.OrbitPrediction

private lemma young {p q r D : ℝ} (hr : 0 < r) (h : p^2 ≤ D*q*r)
    (x d : ℝ) : 4*p*x*d ≤ 4*D*q*x^2 + r*d^2 := by
  apply (mul_le_mul_iff_right₀ hr).mp
  linarith only [sq_nonneg (2*p*x - r*d), mul_le_mul_of_nonneg_right h (sq_nonneg x)]

section Rows

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {μ : Measure Y} [IsProbabilityMeasure μ]

private lemma ci {f : Y → ℝ} (h : Continuous f) : Integrable f μ :=
  ConditionalMoments.integrable_continuous μ ⟨_,h⟩

/-- Only the pointwise comparison and the three masses are used.
The prediction values can be arbitrary real constants. -/
theorem midpoint {p q r f : Y → ℝ} {D : ℝ}
    (cp : Continuous p) (cq : Continuous q) (cr : Continuous r) (cf : Continuous f)
    (mq : ∀ y, 0 < q y) (mr : ∀ y, 0 < r y)
    (np : ∫ y, p y ∂μ = 1) (nq : ∫ y, q y ∂μ = 1) (nr : ∫ y, r y ∂μ = 1)
    (h : ∀ y, p y ^ 2 ≤ D * q y * r y) (u v : ℝ) :
    (u-v)^2 ≤ 2*D*((∫ y, q y * (f y-u)^2 ∂μ) + ∫ y, r y * (f y-v)^2 ∂μ) := by
  have H (y) : p y * (4*(u-v)^2) ≤
      4*D*(q y*(f y-u)^2 + r y*(f y-v)^2) + (q y+r y)*(u-v)^2 := by
    have h' : p y ^ 2 ≤ D*r y*q y := by rw [mul_right_comm]; exact h y
    linarith only [young (mr y) (h y) (u-f y) (u-v), young (mq y) h' (f y-v) (u-v)]
  have he := integral_mono (μ := μ) (ci (by fun_prop)) (ci (by fun_prop)) H
  rw [integral_mul_const, np, integral_add (ci (by fun_prop)) (ci (by fun_prop)),
    integral_const_mul, integral_add (ci (by fun_prop)) (ci (by fun_prop)),
    integral_mul_const, integral_add (ci cq) (ci cr), nq,nr] at he
  linarith only [he]

end Rows

section Rotations

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  {ν : Measure G} [IsProbabilityMeasure ν] [Measure.IsMulLeftInvariant ν]
  {m v : G → ℝ} {D : ℝ}

omit [CompactSpace G] [SecondCountableTopology G] in
private lemma rotated (ν : Measure G) [Measure.IsMulLeftInvariant ν] (f : G → ℝ) (t : G) :
    (∫ g, f (t*g) ∂ν) = ∫ g, f g ∂ν := integral_mul_left_eq_self f t

omit [SecondCountableTopology G] in
private lemma step (cm : Continuous m) (cv : Continuous v) (t : G)
    (h : ∀ g, (m (t*g) - m (t⁻¹*g))^2 ≤ 2*D*(v (t*g) + v (t⁻¹*g))) (u : G) :
    (∫ g, (m ((t*t)*(u*g)) - m (u*g))^2 ∂ν) ≤ 4*D*∫ g, v g ∂ν := by
  have H (g : G) : (m ((t*t)*(u*g)) - m (u*g))^2 ≤
      2*D*(v (((t*t)*u)*g) + v (u*g)) := by
    simpa only [mul_assoc,inv_mul_cancel_left] using h (t*(u*g))
  have he := integral_mono (μ := ν) (ci (by fun_prop)) (ci (by fun_prop)) H
  rw [integral_const_mul,integral_add (ci (by fun_prop)) (ci (by fun_prop)),
    rotated ν v,rotated ν v] at he
  linarith only [he]
omit [SecondCountableTopology G] in
private lemma steps (cm : Continuous m) (cv : Continuous v) (t : G)
    (h : ∀ g, (m (t*g) - m (t⁻¹*g))^2 ≤ 2*D*(v (t*g) + v (t⁻¹*g))) (n : ℕ) :
    (∫ g, (m ((t*t)^n*g)-m g)^2 ∂ν) ≤ 4*D*(n:ℝ)^2*∫ g, v g ∂ν := by
  let d (i : ℕ) (g : G) := m ((t*t)*((t*t)^i*g)) - m ((t*t)^i*g)
  have he (g : G) : (m ((t*t)^n*g)-m g)^2 ≤ (n:ℝ)*∑ i ∈ range n, (d i g)^2 := by
    have hh : ∑ i ∈ range n, d i g = m ((t*t)^n*g)-m g := by
      simpa only [d,pow_succ',mul_assoc,pow_zero,one_mul] using
        sum_range_sub (fun k : ℕ => m ((t*t)^k*g)) n
    rw [← hh]
    simpa only [card_range] using
      (sq_sum_le_card_mul_sum_sq (s := range n) (f := fun i => d i g))
  have hi := integral_mono (μ := ν) (ci (by fun_prop)) (ci (by unfold d; fun_prop)) he
  rw [integral_const_mul, integral_finsetSum _ (fun i _ => ci (by unfold d; fun_prop))] at hi
  refine hi.trans ?_
  have hb (i : ℕ) (_ : i ∈ range n) :
      (∫ g, d i g ^ 2 ∂ν) ≤ 4*D*∫ g, v g ∂ν := step cm cv t h _
  refine (mul_le_mul_of_nonneg_left (sum_le_sum hb) (Nat.cast_nonneg n)).trans_eq ?_
  rw [sum_const,card_range,nsmul_eq_mul]
  ring

variable [Measure.IsMulRightInvariant ν]

/-- A common power length suffices. No measurability of the chosen root
as a function of the target rotation is required. -/
theorem oscillation (cm : Continuous m) (cv : Continuous v) (hm : ∫ g, m g ∂ν = 0)
    (n : ℕ) (h : ∀ x : G, ∃ t : G, (t*t)^n = x ∧
      ∀ g, (m (t*g) - m (t⁻¹*g))^2 ≤ 2*D*(v (t*g) + v (t⁻¹*g))) :
    (∫ g, m g ^ 2 ∂ν) ≤ 2*D*(n:ℝ)^2*∫ g, v g ∂ν := by
  have H (x : G) : (∫ g, (m (x*g) - m g)^2 ∂ν) ≤ 4*D*(n:ℝ)^2*∫ g, v g ∂ν := by
    obtain ⟨t,rfl,ht⟩ := h x
    exact steps cm cv t ht n
  have hc : Continuous (fun x : G × G => (m (x.1*x.2) - m x.2)^2) := by fun_prop
  have hi : Integrable (fun x : G × G => (m (x.1*x.2) - m x.2)^2) (ν.prod ν) := ci hc
  have he := integral_mono (μ := ν) hi.integral_prod_left (integrable_const _) H
  have hrow (g : G) : (∫ x, (m (x*g)-m g)^2 ∂ν) = (∫ x, m x ^ 2 ∂ν) + m g ^ 2 := by
    simp_rw [sub_sq]
    rw [integral_add (ci (by fun_prop)) (integrable_const _),
      integral_sub (ci (by fun_prop)) (ci (by fun_prop)),
      integral_mul_const, integral_const_mul, integral_mul_right_eq_self m g,
      integral_mul_right_eq_self (fun x => m x ^ 2) g,hm]
    simp
  rw [integral_integral_swap hi] at he
  simp_rw [hrow] at he
  rw [integral_add (integrable_const _) (ci (by fun_prop))] at he
  simp only [integral_const,probReal_univ,one_smul] at he
  linarith only [he]


variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {μ : Measure Y} [IsProbabilityMeasure μ]

/-- Average squared prediction compared with the average second moment
for a family of normalized rows indexed by a compact group. -/
theorem contraction {p : G × Y → ℝ} {f : Y → ℝ}
    (cp : Continuous p) (cf : Continuous f) (hp : ∀ g y, 0 < p (g,y))
    (np : ∀ g, (∫ y, p (g,y) ∂μ) = 1)
    (hm : ∫ g, ∫ y, p (g,y) * f y ∂μ ∂ν = 0)
    (n : ℕ) (h : ∀ x : G, ∃ t : G, (t*t)^n = x ∧
      ∀ g y, p (g,y)^2 ≤ D*p (t*g,y)*p (t⁻¹*g,y)) :
    (1+2*D*(n:ℝ)^2) * (∫ g, (∫ y, p (g,y)*f y ∂μ)^2 ∂ν) ≤
      2*D*(n:ℝ)^2 * ∫ g, ∫ y, p (g,y)*f y ^ 2 ∂μ ∂ν := by
  let m (g : G) := ∫ y, p (g,y)*f y ∂μ
  let s (g : G) := ∫ y, p (g,y)*f y ^ 2 ∂μ
  let v (g : G) := s g - m g ^ 2
  have cm : Continuous m :=
    ConditionalMoments.continuous_integral_compact μ
      (fun z : G × Y => p z * f z.2) (by fun_prop)
  have cs : Continuous s :=
    ConditionalMoments.continuous_integral_compact μ
      (fun z : G × Y => p z * f z.2 ^ 2) (by fun_prop)
  have cv : Continuous v := cs.sub (cm.pow 2)
  have hv (g : G) : (∫ y, p (g,y)*(f y-m g)^2 ∂μ) = v g := by
    have e (y : Y) : p (g,y)*(f y-m g)^2 =
        p (g,y)*f y ^ 2 - (p (g,y)*f y)*(2*m g) + p (g,y)*m g ^ 2 := by ring
    simp_rw [e]
    rw [integral_add (ci (by fun_prop)) (ci (by fun_prop)),
      integral_sub (ci (by fun_prop)) (ci (by fun_prop)),integral_mul_const,
      integral_mul_const, np]
    change s g - m g * _ + 1*m g ^ 2 = s g - m g ^ 2
    ring
  have hb : ∀ x : G, ∃ t : G, (t*t)^n = x ∧
      ∀ g, (m (t*g) - m (t⁻¹*g))^2 ≤ 2*D*(v (t*g) + v (t⁻¹*g)) := by
    intro x
    obtain ⟨t,ht,ht'⟩ := h x
    refine ⟨t,ht,fun g => ?_⟩
    rw [← hv, ← hv]
    exact midpoint (by fun_prop) (by fun_prop) (by fun_prop) cf
      (hp _) (hp _) (np g) (np _) (np _) (ht' g) _ _
  have ho := oscillation cm cv hm n hb
  unfold v at ho
  rw [integral_sub (g := fun g => m g ^ 2) (ci cs) (ci (by fun_prop))] at ho
  change (1+2*D*(n:ℝ)^2) * (∫ g, m g ^ 2 ∂ν) ≤ 2*D*(n:ℝ)^2 * ∫ g, s g ∂ν
  linarith only [ho]

end Rotations

end Mettapedia.ProbabilityTheory.OrbitPrediction
