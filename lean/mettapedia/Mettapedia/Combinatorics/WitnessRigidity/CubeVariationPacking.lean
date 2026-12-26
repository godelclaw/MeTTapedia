import Mettapedia.Combinatorics.WitnessRigidity.CubeVariationSplit
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Max

/-!
# Packing distinct integer observations

Inserting a new minimum increases the scaled variance by the sum of
the squares of its distances to the previous observations. Those are
distinct positive integers, so the least cost is attained by a list
of consecutive integers.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CubeVariation
open Finset

variable {A : Type*}

theorem square_lower (s : Finset ℤ) (pos : ∀ x ∈ s, 0 < x) :
    (s.card : ℤ) * (s.card + 1 : ℤ) * (2*s.card + 1 : ℤ) ≤ 6 * ∑ x ∈ s, x^2 := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert x s lt ih =>
    have out : x ∉ s := fun h => (lt x h).false
    have le : insert x s ⊆ Ioc (0 : ℤ) x := by
      intro i hi
      refine mem_Ioc.mpr ⟨pos i hi, ?_⟩
      rcases mem_insert.mp hi with rfl | h
      · exact le_rfl
      · exact (lt _ h).le
    have n : (s.card : ℤ) + 1 ≤ x := by
      have h := card_le_card le
      rw [Int.card_Ioc, card_insert_of_notMem out] at h
      omega
    have sq := pow_le_pow_left₀ (by positivity) n 2
    have h := ih (fun i hi => pos i (mem_insert_of_mem hi))
    rw [sum_insert out, card_insert_of_notMem out, Nat.cast_add, Nat.cast_one]
    linarith only [sq,h]

theorem spread_insert [DecidableEq A] (s : Finset A) (f : A → ℤ)
    {a : A} (out : a ∉ s) :
    spread (insert a s) f = spread s f + ∑ x ∈ s, (f x - f a)^2 := by
  simp only [spread, card_insert_of_notMem out, Nat.cast_add, Nat.cast_one, sum_insert out,
    sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, ← sum_mul, ← mul_sum]
  ring

theorem packed (s : Finset A) (f : A → ℤ) (inj : Set.InjOn f s) :
    (s.card : ℤ)^2 * ((s.card : ℤ)^2 - 1) ≤ 12 * spread s f := by
  classical
  induction s using Finset.induction_on_min_value f with
  | empty => simp [spread]
  | insert a s out low ih =>
    have sub : (s : Set A) ⊆ ↑(insert a s) := fun _ h => mem_insert_of_mem h
    let d (i : A) := f i - f a
    have ix : Set.InjOn d s := fun i hi j hj eq =>
      inj (sub hi) (sub hj) (sub_left_inj.mp eq)
    have pos : ∀ x ∈ s.image d, 0 < x := by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      apply sub_pos.mpr
      exact (low i hi).lt_of_ne fun e => out
        ((inj (mem_insert_self _ _) (sub hi) e).symm ▸ hi)
    have step := square_lower _ pos
    rw [sum_image ix, card_image_of_injOn ix] at step
    unfold d at step
    have rest := ih (inj.mono sub)
    rw [spread_insert s f out, card_insert_of_notMem out, Nat.cast_add, Nat.cast_one]
    linarith only [step, rest]

theorem energy [DecidableEq A] {s : Finset A} {f : Finset A → ℤ} {w : A → ℤ}
    (h : Bounded f w s) (inj : Set.InjOn f s.powerset) :
    (4 : ℤ)^s.card - 1 ≤ 3 * ∑ i ∈ s, w i ^ 2 := by
  have lower := packed s.powerset f inj
  have upper := h.variance
  have card : (s.powerset.card : ℤ)^2 = (4 : ℤ)^s.card := by
    rw [card_powerset, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [card] at lower upper
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (4 : ℤ)^s.card)
  linarith only [lower,upper]

end Mettapedia.Combinatorics.WitnessRigidity.CubeVariation
