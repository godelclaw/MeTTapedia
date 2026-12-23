import Mettapedia.Combinatorics.WitnessRigidity.MomentPriceApproximation

/-!
# Moment agreement bounds observable differences relative to total variation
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
def Agree (k : ℕ) (p : X → ℝ) (q : Y → ℝ) (f : X → A) (g : Y → A) (v : A → ℝ) :=
  ∀ P : Polynomial ℝ, P.natDegree ≤ k →
    contrast p q f g (fun a => P.eval (v a)) = 0

def Within (s : Finset A) (p : X → ℝ) (q : Y → ℝ) (f : X → A) (g : Y → A) :=
  ∀ a, mass p f a ≠ mass q g a → a ∈ s

variable {ε : ℝ}

omit [DecidableEq A] in
theorem residual (hp : Law p)
    (h : ∀ a, mass p f a ≠ mass q g a → |u a| ≤ ε) :
    |mean (rest p q f g) (u ∘ f)| ≤ gap p q f g * ε := by
  rw [mean,gap,sum_mul]
  apply (abs_sum_le_sum_abs ..).trans
  refine sum_le_sum fun x _ => ?_
  have hn := rest_nn hp.nn q f g x
  rcases hn.eq_or_lt with he|he
  · simp [← he]
  rw [abs_mul,abs_of_nonneg hn]
  exact mul_le_mul_of_nonneg_left (h _ (rest_separated hp.nn x he).ne') hn

omit [DecidableEq A] in
theorem variation (hp : Law p) (hq : Law q)
    (h : ∀ a, mass p f a ≠ mass q g a → |u a| ≤ ε) :
    |contrast p q f g u| ≤ 2 * ε * gap p q f g := by
  rw [contrast,cancel hp.nn hq.nn]
  apply (abs_sub _ _).trans
  apply (add_le_add (residual hp h) (residual hq (fun a ha => h a ha.symm))).trans_eq
  rw [gap_symm hq hp]; ring

omit [DecidableEq A] in
theorem bound (hp : Law p) (hq : Law q) (hs : Within s p q f g)
    (hm : Agree k p q f g v) (he : Fits k s v u ε) :
    |contrast p q f g u| ≤ 2 * ε * gap p q f g := by
  obtain ⟨P,hP,h⟩ := he
  let a := fun i => P.eval (v i)
  have hc : contrast p q f g u = contrast p q f g (u - a) := by
    have hh : contrast p q f g a = 0 := hm P hP
    rw [by_record] at hh
    rw [by_record,by_record]
    simp only [Pi.sub_apply,mul_sub,sum_sub_distrib,hh,sub_zero]
  rw [hc]
  exact variation hp hq fun i hi => h i (hs i hi)

omit [DecidableEq A] in
theorem absolute_bound (hp : Law p) (hq : Law q) (hs : Within s p q f g)
    (hm : Agree k p q f g v) (he : Fits k s v u ε) (hn : 0 ≤ ε) :
    |contrast p q f g u| ≤ 2 * ε := by
  exact (bound hp hq hs hm he).trans (mul_le_of_le_one_right (by positivity) (gap_le hp hq f g))

end Mettapedia.Combinatorics.WitnessRigidity.MomentPrice
