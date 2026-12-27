import Mathlib.Data.Complex.BigOperators
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Planar rotations on a signed bipartite graph

Start with every spin at one. A spin with a negative incident sum
can be flipped. At a zero incident sum, a quarter turn followed by
a readjustment across the cut gives a gain controlled by the sum of
squared weights. The two sides need not have the same size, and
one can restrict the first changes to prescribed vertices.
-/

set_option autoImplicit false
noncomputable section

open Finset
open scoped Classical

namespace Mettapedia.Analysis.BipartiteRotations

variable {L R : Type*} [Fintype L] [Fintype R]

/-- Choose signs so the squared output dominates the sum of squared entries. -/
theorem square_sign (A : L → R → ℝ) :
    ∃ b : L → ℝ, (∀ i, b i = 1 ∨ b i = -1) ∧
       (∑ i, ∑ j, A i j ^ 2) ≤ ∑ j, (∑ i, b i * A i j)^2 := by
  let s (f : L → Bool) (i : L) : ℝ := if f i then 1 else -1
  let E (f : L → Bool) := ∑ j, (∑ i, s f i * A i j)^2
  obtain ⟨f,_,h⟩ := exists_max_image univ E univ_nonempty
  have hs (i : L) : s f i = 1 ∨ s f i = -1 := by unfold s; split <;> simp
  refine ⟨s f,hs,?_⟩
  let y (j : R) := ∑ i, s f i * A i j
  have hh (i : L) : (∑ j, A i j ^ 2) ≤ ∑ j, s f i * A i j * y j := by
    let g (l : L) := if l = i then !(f l) else f l
    have hc (j : R) : (∑ l, s g l * A l j) = y j - 2 * (s f i * A i j) := by
      have hp (l : L) : s g l * A l j =
          s f l * A l j - if l = i then 2 * (s f i * A i j) else 0 := by
        by_cases hl : l = i
        · subst l
          cases he : f i <;> simp [g,s,he] <;> ring
        simp [g,s,hl]
      simp_rw [hp]
      simp [sum_sub_distrib,y]
    have he (j : R) : (∑ l, s g l * A l j)^2 =
        y j ^ 2 + 4 * (A i j ^ 2 - s f i * A i j * y j) := by
      rw [hc]
      rcases hs i with hi|hi <;> rw [hi] <;> ring
    have hn := h g (mem_univ g)
    unfold E at hn
    simp_rw [he] at hn
    rw [sum_add_distrib,←mul_sum,sum_sub_distrib] at hn
    change (∑ j, y j ^ 2) + _ ≤ ∑ j, y j ^ 2 at hn
    linarith
  apply (sum_le_sum (s := univ) (fun i _ => hh i)).trans
  rw [sum_comm]
  simp_rw [←sum_mul,y,pow_two]
  exact le_rfl


def payoff (A : L → R → ℝ) (x : L → ℂ) (y : R → ℂ) :=
  ∑ i, ∑ j, A i j * ((x i).re * (y j).re + (x i).im * (y j).im)

theorem payoff_swap (A : L → R → ℝ) (x : L → ℂ) (y : R → ℂ) :
    payoff (fun j i => A i j) y x = payoff A x y := by
  unfold payoff
  rw [sum_comm]
  simp_rw [mul_comm (y _).re,mul_comm (y _).im]

def gain (D t d : ℝ) := max (-t) 0 + if t = 0 then d/(4*D) else 0

def credit (A : L → R → ℝ) (D : ℝ) (S : Finset L) :=
  ∑ i ∈ S, gain D (∑ j, A i j) (∑ j, A i j ^ 2)

private lemma respond {D : ℝ} (hD : 0 < D) (z : ℂ) (hz : ‖z‖ ≤ D) :
    ∃ w : ℂ, ‖w‖ = 1 ∧ (z.im = 0 → w = 1) ∧
      z.re + z.im^2/(2*D) ≤ z.re * w.re + z.im * w.im := by
  by_cases hi : z.im = 0
  · exact ⟨1,norm_one,fun _ => rfl,by simp [hi]⟩
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr (by rintro rfl; simp at hi)
  refine ⟨(‖z‖:ℂ)⁻¹*z,?_,fun h => (hi h).elim,?_⟩
  · rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg _),inv_mul_cancel₀ hn]
  have hb : z.re ≤ ‖z‖ := (le_abs_self _).trans (Complex.abs_re_le_norm _)
  have he : z.re * ((‖z‖:ℂ)⁻¹*z).re + z.im * ((‖z‖:ℂ)⁻¹*z).im = ‖z‖ := by
    rw [← Complex.ofReal_inv]
    simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
      sub_zero,add_zero]
    calc
      _ = ‖z‖⁻¹ * (z.re*z.re+z.im*z.im) := by ring
      _ = ‖z‖ := by
        rw [← Complex.normSq_apply,←Complex.sq_norm,pow_two,inv_mul_cancel_left₀ hn]
  rw [he,add_comm,← le_sub_iff_add_le,div_le_iff₀ (by positivity)]
  nlinarith only [Complex.sq_norm_sub_sq_re z,
    mul_le_mul_of_nonneg_left (show ‖z‖+z.re ≤ 2*D by linarith) (sub_nonneg.mpr hb)]

private lemma choose_right (A : L → R → ℝ) {D : ℝ} (hD : 0 < D)
    (hA : ∀ j, ∑ i, |A i j| ≤ D) (x : L → ℂ) (hx : ∀ i, ‖x i‖ = 1) :
    ∃ y : R → ℂ, (∀ j, ‖y j‖ = 1) ∧
      (∀ j, (∑ i, (x i).im * A i j) = 0 → y j = 1) ∧
      (∑ i, (x i).re * ∑ j, A i j) + (∑ j, (∑ i, (x i).im * A i j)^2)/(2*D)
        ≤ payoff A x y := by
  let z (j : R) := ∑ i, x i * (A i j:ℂ)
  have hz (j : R) : ‖z j‖ ≤ D := by
    refine (norm_sum_le _ _).trans ?_
    simpa [norm_mul,hx,Real.norm_eq_abs] using hA j
  choose y hy hy0 hyb using fun j => respond hD (z j) (hz j)
  have hr (j : R) : (z j).re = ∑ i, (x i).re * A i j := by simp [z,Complex.re_sum]
  have hi (j : R) : (z j).im = ∑ i, (x i).im * A i j := by simp [z,Complex.im_sum]
  refine ⟨y,hy,fun j h => hy0 j ((hi j).trans h),?_⟩
  have he : (∑ i, (x i).re * ∑ j, A i j) = ∑ j, (z j).re := by
    simp_rw [hr,mul_sum]
    rw [sum_comm]
  rw [he,div_eq_mul_inv,sum_mul,←sum_add_distrib,payoff,sum_comm (f := fun i j =>
       A i j * ((x i).re * (y j).re + (x i).im * (y j).im))]
  apply sum_le_sum
  intro j _
  rw [←div_eq_mul_inv,←hi]
  apply (hyb j).trans
  rw [hr,hi,sum_mul,sum_mul,←sum_add_distrib]
  exact sum_le_sum (fun i _ => by exact le_of_eq (by ring))


/-- Start on the left. Only neighbors of the selected vertices need move
on the right. -/
theorem one_side (A : L → R → ℝ) {D : ℝ} (hD : 0 < D)
    (hA : ∀ j, ∑ i, |A i j| ≤ D) (S : Finset L) :
    ∃ (x : L → ℂ) (y : R → ℂ), (∀ i, ‖x i‖ = 1) ∧ (∀ j, ‖y j‖ = 1) ∧
      (∀ i, i ∉ S → x i = 1) ∧ (∀ j, (∀ i ∈ S, A i j = 0) → y j = 1) ∧
      (∑ i, ∑ j, A i j) + 2 * credit A D S ≤ payoff A x y := by
  let t (i : L) := ∑ j, A i j
  let B (i : L) (j : R) := if i ∈ S ∧ t i = 0 then A i j else 0
  obtain ⟨s,hs,hb⟩ := square_sign B
  let x (i : L) : ℂ := if i ∈ S then
    (if t i = 0 then (s i:ℂ)*Complex.I else if t i < 0 then -1 else 1) else 1
  have hx (i : L) : ‖x i‖ = 1 := by
    rcases hs i with hi|hi <;> simp only [x,hi] <;> split_ifs <;> simp
  have hi (i : L) (j : R) : (x i).im * A i j = s i * B i j := by
    simp only [x,B]
    split_ifs <;> simp_all only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,Complex.one_im,Complex.neg_im,neg_zero,mul_one,mul_zero,
      zero_mul,add_zero] <;> grind
  have hr (i : L) :
      t i + 2 * (if i ∈ S then gain D (t i) (∑ j, A i j ^ 2) else 0) =
      (x i).re * t i + (∑ j, B i j ^ 2) * (2*D)⁻¹ := by
    by_cases h : i ∈ S
    · by_cases hz : t i = 0
      · simp [gain,x,h,hz,B]
        ring
      by_cases hl : t i < 0
      · simp [gain,x,B,h,hz,hl,max_eq_left (show 0 ≤ -t i by linarith)]
        ring
      simp [gain,x,B,h,hz,hl,max_eq_right (show -t i ≤ 0 by linarith)]
    simp [x,B,h]
  obtain ⟨y,hy,hy0,hyb⟩ := choose_right A hD hA x hx
  refine ⟨x,y,hx,hy,fun i h => by simp [x,h],?_,?_⟩
  · intro j hj
    apply hy0
    apply sum_eq_zero
    intro i _
    by_cases h : i ∈ S
    · rw [hj i h,mul_zero]
    simp [x,h]
  apply le_trans _ hyb
  have he := sum_congr (s₁ := univ) rfl (fun i _ => hr i)
  rw [sum_add_distrib,←mul_sum,←sum_filter,filter_mem_eq_inter,univ_inter,
      sum_add_distrib,←sum_mul] at he
  change (∑ i, t i) + 2 * (∑ i ∈ S, gain D (t i) (∑ j, A i j ^ 2)) ≤ _
  rw [he,div_eq_mul_inv]
  simp_rw [hi]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hb (by positivity))


/-- Start on the better of the two sides. Vertices outside the two prescribed
sets and their neighbors keep spin one. -/
theorem rotate (A : L → R → ℝ) {D : ℝ} (hD : 0 < D)
    (hl : ∀ i, ∑ j, |A i j| ≤ D) (hr : ∀ j, ∑ i, |A i j| ≤ D)
    (S : Finset L) (T : Finset R) :
    ∃ (x : L → ℂ) (y : R → ℂ), (∀ i, ‖x i‖ = 1) ∧ (∀ j, ‖y j‖ = 1) ∧
      (∀ i, i ∉ S → (∀ j ∈ T, A i j = 0) → x i = 1) ∧
      (∀ j, j ∉ T → (∀ i ∈ S, A i j = 0) → y j = 1) ∧
      (∑ i, ∑ j, A i j) + credit A D S + credit (fun j i => A i j) D T ≤
        payoff A x y := by
  rcases le_total (credit A D S) (credit (fun j i => A i j) D T) with h|h
  · obtain ⟨y,x,hy,hx,hy0,hx0,hp⟩ := one_side (fun j i => A i j) hD hl T
    rw [payoff_swap,sum_comm] at hp
    exact ⟨x,y,hx,hy,fun i _ => hx0 i,fun j hj _ => hy0 j hj,by linarith⟩
  obtain ⟨x,y,hx,hy,hx0,hy0,hp⟩ := one_side A hD hr S
  exact ⟨x,y,hx,hy,fun i hi _ => hx0 i hi,fun j _ => hy0 j,by linarith⟩

end Mettapedia.Analysis.BipartiteRotations
