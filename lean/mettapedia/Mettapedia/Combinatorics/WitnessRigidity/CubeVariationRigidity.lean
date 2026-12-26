import Mettapedia.Combinatorics.WitnessRigidity.CubeVariationPacking

/-!
# Rigidity at the minimum squared cost

Excess squared cost bounds the loss in each directed sum of increments.
At equality every edge in a fixed direction has the same signed increment.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CubeVariation
open Finset


variable {A : Type*} [DecidableEq A] {s : Finset A} {a : A}
  {f : Finset A → ℤ} {w : A → ℤ}

def excess (w : A → ℤ) (s : Finset A) : ℤ :=
  3 * (∑ i ∈ s, w i ^ 2) - (4 ^ s.card - 1)

def flow (f : Finset A → ℤ) (a : A) (s : Finset A) : ℤ :=
  ∑ t ∈ s.powerset, (f (insert a t) - f t)

theorem flow_loss (ha : a ∉ s) (h : Bounded f w (insert a s))
    (inj : Set.InjOn f (insert a s).powerset) :
    3 * (((s.powerset.card : ℤ) * w a)^2 - (flow f a s)^2) ≤
      (s.powerset.card : ℤ)^2 * excess w (insert a s) := by
  have lower := packed _ _ inj
  have u := h.left.variance
  have v := (h.right ha).variance
  have card : ((insert a s).powerset.card : ℤ)^2 = 4 * (s.powerset.card : ℤ)^2 := by
    simp only [card_powerset, card_insert_of_notMem ha, pow_succ, Nat.cast_pow,
      Nat.cast_mul, Nat.cast_ofNat]
    ring
  have size : (4 : ℤ)^(insert a s).card = 4 * (s.powerset.card : ℤ)^2 := by
    rw [card_powerset, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, mul_comm s.card, pow_mul,
      card_insert_of_notMem ha, pow_succ]
    ring
  rw [card, split ha] at lower
  unfold excess flow
  rw [size, sum_insert ha]
  linarith only [lower, u, v]

/-- Every edge is saturated, with one common orientation across the face. -/
theorem tight_direction (ha : a ∉ s) (h : Bounded f w (insert a s))
    (inj : Set.InjOn f (insert a s).powerset) (eq : excess w (insert a s) = 0) :
    ∃ d : ℤ, |d| = w a ∧ ∀ t ⊆ s, f (insert a t) - f t = d := by
  let m := (s.powerset.card : ℤ) * w a
  have up : |flow f a s| ≤ m := h.sum_edges ha
  have pos := (abs_nonneg _).trans up
  have mag : |flow f a s| = m := by
    have low := flow_loss ha h inj
    rw [eq, mul_zero] at low
    have sq : (flow f a s)^2 = m^2 := by
      have u := pow_le_pow_left₀ (abs_nonneg _) up 2
      rw [sq_abs] at u
      exact le_antisymm u (by unfold m; linarith only [low])
    exact ((sq_eq_sq_iff_abs_eq_abs _ _).mp sq).trans (abs_of_nonneg pos)
  let g (t : Finset A) := f (insert a t) - f t
  have pt (t) (ht : t ∈ s.powerset) : |g t| ≤ w a := by
    have sub := mem_powerset.mp ht
    exact h a (mem_insert_self _ _) t (sub.trans (subset_insert _ _)) (fun e => ha (sub e))
  have wp := (abs_nonneg _).trans (pt ∅ (mem_powerset.mpr (empty_subset _)))
  rcases (abs_eq pos).mp mag with e | e
  · have u : ∀ t ∈ s.powerset, g t ≤ w a := fun t ht => (abs_le.mp (pt t ht)).2
    have same := (sum_eq_sum_iff_of_le u).mp (by rw [sum_const, nsmul_eq_mul]; exact e)
    exact ⟨w a, abs_of_nonneg wp, fun t ht => same t (mem_powerset.mpr ht)⟩
  · have l : ∀ t ∈ s.powerset, -w a ≤ g t := fun t ht => (abs_le.mp (pt t ht)).1
    have same := (sum_eq_sum_iff_of_le l).mp (by
      rw [sum_const, nsmul_eq_mul, mul_neg]
      exact e.symm)
    exact ⟨-w a, (abs_neg _).trans (abs_of_nonneg wp),
      fun t ht => (same t (mem_powerset.mpr ht)).symm⟩

theorem affine (h : Bounded f w s) (inj : Set.InjOn f s.powerset) (eq : excess w s = 0) :
    ∃ d : A → ℤ, (∀ a ∈ s, |d a| = w a) ∧
      ∀ t ⊆ s, f t = f ∅ + ∑ a ∈ t, d a := by
  let d (a : A) := f {a} - f ∅
  have step (i : A) (hi : i ∈ s) :
      |d i| = w i ∧ ∀ t ⊆ s, i ∉ t → f (insert i t) - f t = d i := by
    have e := insert_erase hi
    obtain ⟨x,mag,incr⟩ := tight_direction (notMem_erase i s) (f := f) (w := w)
      (by rw [e]; exact h) (by rw [e]; exact inj) (by rw [e]; exact eq)
    have id : d i = x := incr ∅ (empty_subset _)
    rw [id]
    exact ⟨mag, fun t ht out => incr t (subset_erase.mpr ⟨ht,out⟩)⟩
  refine ⟨d, fun i hi => (step i hi).1, ?_⟩
  intro t
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t out ih =>
    intro sub
    obtain ⟨hi,ht⟩ := insert_subset_iff.mp sub
    rw [sum_insert out]
    linarith only [(step i hi).2 t ht out, ih ht]

end Mettapedia.Combinatorics.WitnessRigidity.CubeVariation
