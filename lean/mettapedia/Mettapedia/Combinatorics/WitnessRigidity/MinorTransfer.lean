import Mettapedia.Combinatorics.WitnessRigidity.TensorCompose

/-!
# Count a refinement by the old Taylor coefficients of one polynomial
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Minor
open Finset MvPolynomial
open scoped Classical
open Jet Mass Tensor

variable {n k : ℕ}

variable {Y Z : Type*}

theorem Supports.weaken {f : Point n → Y} {a b : ℚ} (h : Supports f a) (l : b ≤ a) :
    Supports f b := by
  obtain ⟨μ,p,u,r⟩ := h
  exact ⟨μ,p,u,fun q z => (mul_le_mul_of_nonneg_right l (rate_pos _).le).trans (r q z)⟩

theorem weighted {f : Point n → Y} {a₀ : ℚ} (h : Supports f a₀) (ha : 0 ≤ a₀)
    (g : Point (n+k) → Z) (read : Z → Y)
    (old : ∀ x t, read (g (join x t)) = f x)
    {p : Test (n+k)} (z : p ≠ 0)
    (loc : ∀ (x : Point n) (d : Power n), (sectionAt p x d : Test k) ≠ 0 →
      Supports (g ∘ join x) (3^k * pay (Finsupp.degree d) * rate (sectionAt p x d : Test k).totalDegree)) :
    Supports g (a₀ * 3^k * rate p.totalDegree) := by
  obtain ⟨μ,a,b,c⟩ := h
  obtain ⟨e,j,r⟩ := exists_max_image _ Finsupp.degree
    (support_nonempty.mpr ((map_ne_zero_iff _ (columns n k).injective).mpr z))
  let q := (columns n k p).coeff e
  have t : q ≠ 0 := mem_support_iff.mp j
  let s := Finsupp.degree e
  have u : q.totalDegree + s ≤ p.totalDegree := allowance t
  let price (x : Point n) := (3:ℚ)^k * score q x * rate s
  have pos (x : Point n) : 0 ≤ price x :=
    mul_nonneg (mul_nonneg (by positivity) (score_pos _ _).le) (rate_pos _).le
  have l (x : Point n) : Supports (g ∘ join x) (price x) := by
    obtain ⟨d,y,i⟩ := least t x
    have m : (sectionAt p x d : Test k).coeff e ≠ 0 := by rw [section_coeff]; exact y
    have w : (sectionAt p x d : Test k) ≠ 0 := by intro w; simp [w] at m
    have l : (sectionAt p x d : Test k).totalDegree ≤ s := by
      obtain ⟨i,m,l⟩ := top w
      rw [l]
      apply r i
      apply mem_support_iff.mpr
      intro a
      rw [section_coeff,a,map_zero] at m
      simp at m
    apply Supports.weaken (loc x d w)
    rw [i]
    exact mul_le_mul_of_nonneg_left (rate_anti l)
      (mul_nonneg (by positivity) (score_pos _ _).le)
  unfold Supports at l
  choose ν y m w using l
  refine ⟨combine μ ν,fun u => mul_nonneg (a _) (y _ _),b.extend a g read old m,
    conditional a y (mul_nonneg (mul_nonneg ha (by positivity)) (rate_pos _).le) pos ?_ w⟩
  have t' := (c.mul a ha t le_rfl).scale
    (mul_nonneg (show (0:ℚ) ≤ 3^k by positivity) (rate_pos s).le)
  have eq (x : Point n) : μ x * price x = μ x * score q x * (3^k * rate s) := by
    unfold price; ring
  simp_rw [eq]
  intro p v
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (rate_pos _).le) (t' p v)
  have l' := mul_le_mul_of_nonneg_left (rate_anti u)
    (mul_nonneg ha (show (0:ℚ) ≤ 3^k by positivity))
  rw [rate_add] at l'
  exact l'.trans_eq (by ring)

theorem transfer {f : Point n → Y} (h : Shared f)
    (g : Point (n+k) → Z) (read : Z → Y)
    (old : ∀ x t, read (g (join x t)) = f x)
    {p : Test (n+k)} (z : p ≠ 0) (v : p.totalDegree ≤ k)
    (loc : ∀ (x : Point n) (d : Power n), (sectionAt p x d : Test k) ≠ 0 →
      Supports (g ∘ join x) (3^k * pay (Finsupp.degree d) * rate (sectionAt p x d : Test k).totalDegree)) :
    Shared g := by
  change Supports g (2^(n+k))
  apply Supports.weaken (weighted (a₀ := 2^n) h (by positivity) g read old z loc)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (rate_anti v)
    (show (0:ℚ) ≤ 2^n * 3^k by positivity))
  rw [pow_add,rate, mul_assoc, ← mul_pow]
  norm_num

end Mettapedia.Combinatorics.WitnessRigidity.Minor
