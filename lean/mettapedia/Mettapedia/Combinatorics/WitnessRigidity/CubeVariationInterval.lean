import Mettapedia.Combinatorics.WitnessRigidity.CubeVariationRigidity

/-!
# Interval structure at the packing bound

A large extreme gap has a direct cost in the sum of squared distances.
The resulting equality criterion works for any nonempty finite sample.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CubeVariation
open Finset


variable {A : Type*}

theorem square_tight {s : Finset ℤ} (pos : ∀ x ∈ s, 0 < x)
    (eq : (s.card : ℤ) * (s.card + 1 : ℤ) * (2*s.card + 1 : ℤ) = 6 * ∑ x ∈ s, x^2)
    {x : ℤ} (hx : x ∈ s) : x ≤ (s.card : ℤ) := by
  have rest := square_lower (s.erase x) (fun y hy => pos y (mem_of_mem_erase hy))
  have card : (s.card : ℤ) = ((s.erase x).card : ℤ) + 1 := by
    exact_mod_cast (card_erase_add_one hx).symm
  have value : x^2 ≤ (s.card : ℤ)^2 := by
    rw [← sum_erase_add _ (fun y => y ^ 2) hx, card] at eq
    rw [card]
    linarith only [rest, eq]
  by_contra! h
  nlinarith only [value, h, (by positivity : 0 ≤ (s.card : ℤ))]

theorem packed_width {s : Finset A} {f : A → ℤ} (inj : Set.InjOn f s)
    (eq : (s.card : ℤ)^2 * ((s.card : ℤ)^2 - 1) = 12 * spread s f)
    {a : A} (ha : a ∈ s) (low : ∀ i ∈ s, f a ≤ f i) {b : A} (hb : b ∈ s) :
    f b - f a < (s.card : ℤ) := by
  classical
  by_cases same : b = a
  · rw [same, sub_self]
    exact_mod_cast card_pos.mpr ⟨a,ha⟩
  let t := s.erase a
  have sub : (t : Set A) ⊆ s := coe_subset.mpr (erase_subset _ _)
  let d (i : A) := f i - f a
  have ix : Set.InjOn d t := fun i hi j hj e =>
    inj (sub hi) (sub hj) (sub_left_inj.mp e)
  have pos : ∀ x ∈ t.image d, 0 < x := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    apply sub_pos.mpr
    exact (low i (sub hi)).lt_of_ne fun e => (mem_erase.mp hi).1 (inj (sub hi) ha e.symm)
  have card : (s.card : ℤ) = (t.card : ℤ) + 1 := by
    exact_mod_cast (card_erase_add_one ha).symm
  have step : spread s f = spread t f + ∑ i ∈ t, d i ^ 2 := by
    simpa only [t, insert_erase ha] using spread_insert t f (notMem_erase a s)
  have tight : ((t.image d).card : ℤ) * ((t.image d).card + 1 : ℤ) *
      (2*(t.image d).card + 1 : ℤ) = 6 * ∑ x ∈ t.image d, x^2 := by
    refine le_antisymm (square_lower _ pos) ?_
    rw [sum_image ix, card_image_of_injOn ix]
    rw [step, card] at eq
    linarith only [packed t f (inj.mono sub), eq]
  have v := square_tight pos tight (mem_image_of_mem d (show b ∈ t from mem_erase.mpr ⟨same,hb⟩))
  rw [card_image_of_injOn ix] at v
  change d b < _
  omega

variable [DecidableEq A] {s : Finset A} {f : Finset A → ℤ} {w : A → ℤ}

theorem tight_packing (h : Bounded f w s) (inj : Set.InjOn f s.powerset)
    (eq : excess w s = 0) :
    (s.powerset.card : ℤ)^2 * ((s.powerset.card : ℤ)^2 - 1) = 12 * spread s.powerset f := by
  refine le_antisymm (packed _ _ inj) ?_
  have card : (s.powerset.card : ℤ)^2 = (4 : ℤ)^s.card := by
    rw [card_powerset, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, mul_comm, pow_mul]
    norm_num
  have e : (s.powerset.card : ℤ)^2 - 1 = 3 * ∑ i ∈ s, w i ^ 2 := by
    unfold excess at eq
    rw [card]
    linarith only [eq]
  rw [e]
  linarith only [h.variance]

end Mettapedia.Combinatorics.WitnessRigidity.CubeVariation
