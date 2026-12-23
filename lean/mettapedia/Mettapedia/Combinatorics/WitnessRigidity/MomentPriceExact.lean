import Mettapedia.Combinatorics.WitnessRigidity.MomentPriceProportional

/-!
# Equality relative to total variation on the smallest nontrivial spectrum
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.MomentPrice
open Finset Mettapedia.Combinatorics.WitnessRigidity.JointTest
  Mettapedia.Combinatorics.WitnessRigidity.ObservationLaw
open scoped Classical
variable {A : Type*} [DecidableEq A] {s : Finset A} {v u : A → ℝ} {k : ℕ}
variable {X Y : Type*} [Fintype X] [Fintype Y]
variable {p : X → ℝ} {q : Y → ℝ} {f : X → A} {g : Y → A}
open CompletionMoment
omit [DecidableEq A] in
theorem bit_fit (s : Finset A) (v : A → ℝ) (k : ℕ) (B : A → Prop) :
    Fits k s v (JointTest.bit B) (1/2) := by
  refine ⟨Polynomial.C (1/2),by simp,fun a _ => ?_⟩
  by_cases ha : B a <;> norm_num [JointTest.bit,ha]

theorem signs_gap (hv : Set.InjOn v s) (hs : s.card = k + 2)
    (hp : Law p) (hq : Law q) (hw : Within s p q f g) (hm : Agree k p q f g v) :
    |contrast p q f g (signs s v)| = 2 * gap p q f g := by
  apply le_antisymm
  · simpa only [mul_one] using variation hp hq
      (u := signs s v) (f := f) (g := g) (ε := 1) (fun _ _ => (norm_direction _).le)
  let B := surplus p q f g
  have he : |contrast p q f g (JointTest.bit B)| = gap p q f g := by
    rw [contrast,gap_eq hp.nn hq.nn,abs_of_nonneg (gap_nn hp.nn _ _ _)]
  rw [proportional hv hs hw hm,abs_mul] at he
  have hh := mul_le_mul_of_nonneg_right (lower hv hs (bit_fit s v k B))
    (abs_nonneg (contrast p q f g (signs s v)))
  linarith

theorem exact_relative (hv : Set.InjOn v s) (hs : s.card = k + 2)
    (hp : Law p) (hq : Law q) (hw : Within s p q f g) (hm : Agree k p q f g v)
    (u : A → ℝ) :
    |contrast p q f g u| = 2 * |remainder s v u| * gap p q f g := by
  rw [proportional hv hs hw hm,abs_mul,signs_gap hv hs hp hq hw hm]
  ring

omit [DecidableEq A] in
theorem no_overlap (hp : Law p) (hq : Law q) (he : gap p q f g = 1) (a : A) :
    min (mass p f a) (mass q g a) = 0 := by
  rw [gap,rest,Pi.sub_def,sum_sub_distrib,hp.total] at he
  have hz : ∑ x, shared p q f g x = 0 := by linarith
  rw [← shared_mass hp.nn hq.nn]
  exact sum_eq_zero fun x _ => by
    simp [(sum_eq_zero_iff_of_nonneg (fun i _ => shared_nn hp.nn hq.nn f g i)).mp hz x
      (mem_univ x)]

theorem peak (hv : Set.InjOn v s) (hs : s.card = k + 2)
    (hp : Law p) (hq : Law q) (hw : Within s p q f g) (hm : Agree k p q f g v)
    (hd : contrast p q f g u ≠ 0)
    (he : |contrast p q f g u| = 2 * |remainder s v u|) :
    gap p q f g = 1 ∧ ∀ a ∈ s,
      (0 < mass p f a ∧ mass q g a = 0) ∨ (0 < mass q g a ∧ mass p f a = 0) := by
  have hg : gap p q f g = 1 := by
    have hh := exact_relative hv hs hp hq hw hm u
    rw [← he] at hh
    exact mul_left_cancel₀ (abs_pos.mpr hd).ne' (hh.symm.trans (mul_one _).symm)
  refine ⟨hg,fun a ha => ?_⟩
  have hn := all_changed hv hs hw hm hd ha
  have ho := no_overlap hp hq hg a
  rcases hn.lt_or_gt with h|h
  · rw [min_eq_left h.le] at ho
    exact Or.inr ⟨ho ▸ h,ho⟩
  rw [min_eq_right h.le] at ho
  exact Or.inl ⟨ho ▸ h,ho⟩

end Mettapedia.Combinatorics.WitnessRigidity.MomentPrice
