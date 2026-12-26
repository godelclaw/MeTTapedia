import Mettapedia.Combinatorics.WitnessRigidity.CubeVariationReflect

/-!
# Binary weights are forced

At an exact prefix of length j, every unused coordinate weighs at least
2^j by counting. A representation of 2^j then forces an unused coordinate
of exactly that weight. Induction recovers the full list without any
assumption about the order of the coordinates.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CubeVariation
open Finset


variable {A : Type*} [DecidableEq A] {s : Finset A} {a : A}
  {f : Finset A → ℤ} {w : A → ℤ}

/-- Every power of two from 1 to 2^(n−1) occurs, once each. -/
def Dyadic (w : A → ℤ) (s : Finset A) : Prop :=
  s.image w = (range s.card).image (fun j => (2 : ℤ)^j)

omit [DecidableEq A] in
theorem Distinct.mono (inj : Distinct w s) {t : Finset A} (sub : t ⊆ s) : Distinct w t :=
  Set.InjOn.mono (fun _ hx => mem_powerset.mpr ((mem_powerset.mp hx).trans sub)) inj

theorem next_bit (pos : ∀ i ∈ s, 0 ≤ w i) (inj : Distinct w s)
    (full : s.powerset.image (cost w) = Ico (0 : ℤ) (2 ^ s.card))
    {t : Finset A} (sub : t ⊆ s) (lt : t.card < s.card) (width : cost w t + 1 = 2 ^ t.card) :
    ∃ i ∈ s, i ∉ t ∧ w i = 2 ^ t.card := by
  have inside : (2 : ℤ)^t.card ∈ s.powerset.image (cost w) := by
    rw [full]
    exact mem_Ico.mpr ⟨by positivity, pow_right_strictMono₀ (by decide : (1 : ℤ) < 2) lt⟩
  obtain ⟨u,hu,eu⟩ := mem_image.mp inside
  have us := mem_powerset.mp hu
  have bad : ¬u ⊆ t := by
    intro ut
    have le : cost w u ≤ cost w t :=
      sum_le_sum_of_subset_of_nonneg ut (fun i hi _ => pos i (sub hi))
    omega
  obtain ⟨i,hi,out⟩ := not_subset.mp bad
  have sub' := insert_subset_iff.mpr ⟨us hi,sub⟩
  have large := width_count (fun j hj => pos j (sub' hj)) (inj.mono sub')
  have small : w i ≤ cost w u := single_le_sum (fun j hj => pos j (us hj)) hi
  rw [card_insert_of_notMem out, pow_succ, cost, sum_insert out] at large
  unfold cost at width
  exact ⟨i,us hi,out,by omega⟩

theorem tight_weights (pos : ∀ i ∈ s, 0 ≤ w i) (inj : Distinct w s)
    (eq : excess w s = 0) : Dyadic w s := by
  have step := @next_bit _ _ s w pos inj (tight_range pos inj eq)
  have initial (j : ℕ) (hj : j ≤ s.card) :
      ∃ t ⊆ s, t.card = j ∧ cost w t + 1 = 2 ^ t.card := by
    induction j with
    | zero => exact ⟨∅,empty_subset _,rfl,by simp [cost]⟩
    | succ j ih =>
      obtain ⟨t,sub,size,width⟩ := ih (by omega)
      obtain ⟨i,hi,out,val⟩ := step (t := t) sub (by omega) width
      refine ⟨insert i t,insert_subset_iff.mpr ⟨hi,sub⟩,by simp [out,size],?_⟩
      rw [cost, sum_insert out, card_insert_of_notMem out, pow_succ]
      unfold cost at width
      omega
  unfold Dyadic
  symm
  apply eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    have lt := mem_range.mp hj
    obtain ⟨t,sub,size,width⟩ := initial j lt.le
    obtain ⟨i,hi,_,val⟩ := step (t := t) sub (by omega) width
    exact mem_image.mpr ⟨i,hi,by rw [val,size]⟩
  · rw [card_image_of_injective _ (pow_right_strictMono₀ (by decide : (1 : ℤ) < 2)).injective,
      card_range]
    exact card_image_le

theorem rigidity (h : Bounded f w s) (inj : Set.InjOn f s.powerset) (eq : excess w s = 0) :
    Dyadic w s ∧ ∃ d : A → ℤ, (∀ a ∈ s, |d a| = w a) ∧
      ∀ t ⊆ s, f t = f ∅ + ∑ a ∈ t, d a := by
  obtain ⟨d,mag,form⟩ := affine h inj eq
  have pos := fun i hi => (abs_nonneg _).trans (mag i hi).le
  exact ⟨tight_weights pos (reflect_affine inj mag form) eq,d,mag,form⟩

end Mettapedia.Combinatorics.WitnessRigidity.CubeVariation
