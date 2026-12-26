import Mettapedia.Combinatorics.WitnessRigidity.CubeVariationInterval
import Mathlib.Data.Finset.SymmDiff

/-!
# Orienting the cube

Reflect exactly the decreasing coordinates of an affine observation.
After translation the resulting observation is the sum of the unsigned
weights, with all distinct values preserved.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CubeVariation
open Finset

open scoped symmDiff

variable {A : Type*} [DecidableEq A] {s : Finset A} {a : A}
  {f : Finset A → ℤ} {w : A → ℤ}

/-- Sum of coordinate bounds on a face. -/
def cost (w : A → ℤ) (t : Finset A) : ℤ := ∑ i ∈ t, w i

theorem flip_sum {d : A → ℤ} (abs : ∀ i ∈ s, |d i| = w i) {t : Finset A} (sub : t ⊆ s) :
    let b := s.filter (fun i => d i < 0)
    cost d (t ∆ b) = cost d b + cost w t := by
  intro b
  have pos : ∑ i ∈ t \ b, d i = ∑ i ∈ t \ b, w i := by
    refine sum_congr rfl fun i hi => ?_
    obtain ⟨hit,out⟩ := mem_sdiff.mp hi
    have nonneg : 0 ≤ d i := le_of_not_gt fun neg => out (mem_filter.mpr ⟨sub hit, neg⟩)
    exact (abs_of_nonneg nonneg).symm.trans (abs i (sub hit))
  have neg : ∑ i ∈ t ∩ b, d i = -(∑ i ∈ t ∩ b, w i) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun i hi => ?_
    obtain ⟨his,lt⟩ := mem_filter.mp (mem_inter.mp hi).2
    rw [← abs i his, abs_of_neg lt, neg_neg]
  have dis : Disjoint (t \ b) (b \ t) :=
    disjoint_left.mpr fun _ ht hb => (mem_sdiff.mp ht).2 (mem_sdiff.mp hb).1
  have u := sum_sdiff (f := d) (show t ∩ b ⊆ b from inter_subset_right)
  have v := sum_sdiff (f := w) (show t ∩ b ⊆ t from inter_subset_left)
  rw [sdiff_inter_self_right] at u
  rw [sdiff_inter_self_left] at v
  unfold cost
  rw [Finset.symmDiff_def, sum_union dis]
  linarith only [pos, neg, u, v]

def Distinct (w : A → ℤ) (s : Finset A) : Prop :=
  Set.InjOn (cost w) s.powerset

theorem reflect_affine {d : A → ℤ} (inj : Set.InjOn f s.powerset)
    (abs : ∀ i ∈ s, |d i| = w i)
    (form : ∀ t ⊆ s, f t = f ∅ + ∑ i ∈ t, d i) : Distinct w s := by
  let b := s.filter (fun i => d i < 0)
  have sub {t : Finset A} (ht : t ∈ s.powerset) : t ∆ b ⊆ s :=
    symmDiff_subset_union.trans (union_subset (mem_powerset.mp ht) (filter_subset _ _))
  have spec {t : Finset A} (ht : t ∈ s.powerset) :
      f (t ∆ b) = f ∅ + (cost d b + cost w t) :=
    (form _ (sub ht)).trans (congrArg (f ∅ + ·) (flip_sum abs (mem_powerset.mp ht)))
  intro u hu v hv e
  apply (symmDiff_left_inj (b := b)).mp
  apply inj (mem_powerset.mpr (sub hu)) (mem_powerset.mpr (sub hv))
  rw [spec hu, spec hv, e]

theorem cost_bounded (pos : ∀ i ∈ s, 0 ≤ w i) : Bounded (cost w) w s := by
  intro i hi t _ out
  simp [cost, sum_insert out, abs_of_nonneg (pos i hi)]

omit [DecidableEq A] in
theorem width_count (pos : ∀ i ∈ s, 0 ≤ w i) (inj : Distinct w s) :
    (2 : ℤ)^s.card ≤ cost w s + 1 := by
  have sub : s.powerset.image (cost w) ⊆ Icc (0 : ℤ) (cost w s) := by
    intro x hx
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
    have st := mem_powerset.mp ht
    exact mem_Icc.mpr ⟨sum_nonneg fun i hi => pos i (st hi),
      sum_le_sum_of_subset_of_nonneg st (fun i hi _ => pos i hi)⟩
  have h := card_le_card sub
  have nonneg : 0 ≤ cost w s := sum_nonneg pos
  rw [card_image_of_injOn inj, card_powerset, Int.card_Icc] at h
  have h' : (((2 : ℕ)^s.card : ℕ) : ℤ) ≤ cost w s + 1 := by omega
  simpa using h'

theorem tight_range (pos : ∀ i ∈ s, 0 ≤ w i) (inj : Distinct w s) (eq : excess w s = 0) :
    s.powerset.image (cost w) = Ico (0 : ℤ) (2 ^ s.card) := by
  have width := tight_packing (cost_bounded pos) inj eq
  have low : ∀ t ∈ s.powerset, cost w ∅ ≤ cost w t := by
    intro t ht
    simp only [cost, sum_empty]
    exact sum_nonneg fun i hi => pos i (mem_powerset.mp ht hi)
  apply eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
    have small := packed_width inj width (mem_powerset.mpr (empty_subset _)) low ht
    have h := low _ ht
    simp only [cost, sum_empty, sub_zero, card_powerset, Nat.cast_pow, Nat.cast_ofNat] at small h
    exact mem_Ico.mpr ⟨h,small⟩
  · rw [card_image_of_injOn inj, card_powerset, Int.card_Ico, sub_zero]
    simp

end Mettapedia.Combinatorics.WitnessRigidity.CubeVariation
