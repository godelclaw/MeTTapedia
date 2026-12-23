import Mettapedia.Combinatorics.WitnessRigidity.OrbitExponent
import Mathlib.Algebra.Module.Pi

/-!
# Real code lengths for finite observations

The weights are exp of minus the length. A length may describe a
conditional report, including on an empty part of the population.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Resampling
open Finset Real Orbit

variable {A B : Type*} {S : Finset A} {T : Finset B}

def Code (S : Finset A) (l : A → ℝ) : Prop :=
  ∑ a ∈ S, exp (-l a) ≤ 1

theorem Code.ratio {w : A → ℕ} {n : ℕ} (p : 0 < n)
    (q : ∀ a ∈ S, 0 < w a) (h : ∑ a ∈ S, w a ≤ n) :
    Code S (fun a => log n - log (w a)) := by
  have t (a : A) (ha : a ∈ S) :
      exp (-(log n - log (w a))) = (w a : ℝ) / n := by
    rw [neg_sub,exp_sub,exp_log (by exact_mod_cast q a ha),exp_log (by positivity)]
  unfold Code
  rw [sum_congr rfl t]
  simp_rw [div_eq_mul_inv,← sum_mul,← div_eq_mul_inv]
  rw [div_le_one (by positivity)]
  exact_mod_cast h

theorem Code.size {n : ℕ} (h : #S ≤ n) : Code S (fun _ => log n) := by
  by_cases a : n = 0
  · have i : S = ∅ := card_eq_zero.mp (by omega)
    simp [Code,i]
  simpa using Code.ratio (S := S) (w := fun _ => 1) (Nat.pos_of_ne_zero a)
    (by simp) (by simpa)

theorem Code.pull {l : B → ℝ} (h : Code T l) (f : A → B)
    (a : ∀ x ∈ S, f x ∈ T) (b : Set.InjOn f S) :
    Code S (fun x => l (f x)) := by
  classical
  unfold Code
  rw [← sum_image b (f := fun y => exp (-l y))]
  exact le_trans (sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr a)
    (fun _ _ _ => (exp_pos _).le)) h

theorem Code.mono {l m : A → ℝ} (h : Code S l) (e : ∀ a ∈ S, l a ≤ m a) : Code S m :=
  le_trans (sum_le_sum fun a ha => exp_le_exp.mpr (neg_le_neg (e a ha))) h

theorem Code.branch [DecidableEq B] {l : B → ℝ} {m : A → ℝ} (h : Code T l)
    (f : A → B) (a : ∀ x ∈ S, f x ∈ T)
    (c : ∀ y ∈ T, Code (S.filter fun x => f x = y) m) :
    Code S (fun x => l (f x) + m x) := by
  unfold Code
  rw [← sum_fiberwise_of_maps_to a]
  apply le_trans _ h
  apply sum_le_sum
  intro y hy
  calc
    _ = exp (-l y) * ∑ x ∈ S.filter (fun x => f x = y), exp (-m x) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro x hx
      dsimp only
      rw [(mem_filter.mp hx).2,neg_add,exp_add]
    _ ≤ _ := mul_le_of_le_one_right (exp_pos _).le (c y hy)

theorem Code.both {l : A → ℝ} {m : B → ℝ} (h : Code S l) (k : Code T m) :
    Code (S ×ˢ T) (fun p => l p.1 + m p.2) := by
  unfold Code
  rw [sum_product]
  simp_rw [neg_add,exp_add,← mul_sum,← sum_mul]
  exact (mul_le_of_le_one_right (sum_nonneg fun _ _ => (exp_pos _).le) k).trans h

/-- A finite law with strictly positive support. -/
structure Law (S : Finset A) where
  p : A → ℝ
  pos : ∀ a ∈ S, 0 < p a
  total : ∑ a ∈ S, p a = 1

namespace Law

def mean (P : Law S) : (A → ℝ) →ₗ[ℝ] ℝ where
  toFun v := ∑ a ∈ S, P.p a * v a
  map_add' u v := by simp [mul_add,sum_add_distrib]
  map_smul' r u := by simp [mul_left_comm _ r, mul_sum]

theorem const (P : Law S) (x : ℝ) : P.mean (fun _ => x) = x := by
  change (∑ a ∈ S, P.p a * x) = x
  rw [← sum_mul,P.total,one_mul]

theorem le (P : Law S) {u v : A → ℝ} (t : ∀ a ∈ S, u a ≤ v a) :
    P.mean u ≤ P.mean v :=
  sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (t a ha) (P.pos a ha).le

theorem lengths (P : Law S) {u v : A → ℝ} (exactCost : ∀ a ∈ S, -log (P.p a) = u a)
    (test : Code S v) : P.mean u ≤ P.mean v := by
  have t := weighted S P.p (fun a => exp (-v a)) 1 1 P.pos
    (fun _ _ => exp_pos _) one_pos one_pos P.total test
  have e : P.mean u = -(∑ a ∈ S, P.p a * log (P.p a)) := by
    unfold mean
    simp only [LinearMap.coe_mk,AddHom.coe_mk,← sum_neg_distrib]
    apply sum_congr rfl
    intro a ha
    rw [← exactCost a ha,mul_neg]
  simp only [log_exp,log_one,mul_neg,sum_neg_distrib] at t
  rw [e]
  change _ ≤ ∑ a ∈ S, P.p a * v a
  linarith

end Law

end Mettapedia.Combinatorics.WitnessRigidity.Resampling
