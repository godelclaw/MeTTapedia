import Mettapedia.Combinatorics.WitnessRigidity.SecondWeight

/-!
# The entire open interval between one and three halves

Allowing any check on at least five bits, together with the four-bit
second-weight check, classifies every Boolean ternary indicator in this
range. No uniform bound on the number of participating labels is imposed.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

private theorem signed_range (a : F) (k : ℕ) :
    -2 ≤ (-1:ℤ)^k * contrast a ∧ (-1:ℤ)^k * contrast a ≤ 2 := by
  by_cases h : Even k
  · rw [h.neg_one_pow,one_mul]; unfold contrast; split <;> decide
  · rw [(Nat.not_even_iff_odd.mp h).neg_one_pow,neg_one_mul]
    unfold contrast; split <;> decide

private theorem large_slice {k : ℕ} {w M : ℤ} (hm : 0 < M) (hk : 5 ≤ k)
    (a : F) (he : (2:ℤ)^k * (3*w - 4*M) = 4*M * ((-1)^k * contrast a)) :
    M < w ∧ 2*w < 3*M := by
  have hp : (32:ℤ) ≤ 2^k := by
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) hk
    have e : (32:ℕ) ≤ 2^k := h
    exact_mod_cast e
  have hb := signed_range a k
  have hlo := mul_le_mul_of_nonneg_left hb.1 (show 0 ≤ 4*M by omega)
  have hhi := mul_le_mul_of_nonneg_left hb.2 (show 0 ≤ 4*M by omega)
  rw [← he] at hlo hhi
  constructor
  · by_contra! h
    have ht := mul_le_mul_of_nonpos_right hp (show 3*w-4*M ≤ 0 by omega)
    omega
  · by_contra! h
    have ht := mul_le_mul_of_nonneg_right hp (show 0 ≤ 3*w-4*M by omega)
    omega

private theorem small_slice {k : ℕ} {w M : ℤ} (hm : 0 < M) (hk : k ≤ 4)
    (a : F) (he : (2:ℤ)^k * (3*w - 4*M) =
      4*M * ((-1)^k * contrast (2 - (a + k)))) :
    (M < w ∧ 2*w < 3*M) ↔ k = 4 ∧ a ≠ 2 := by
  rcases (show k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 by omega) with rfl|rfl|rfl|rfl|rfl
  all_goals
    try simp only [show (0:ℕ) ≠ 4 by decide, show (1:ℕ) ≠ 4 by decide,
      show (2:ℕ) ≠ 4 by decide, show (3:ℕ) ≠ 4 by decide, false_and, true_and, iff_false]
  all_goals unfold contrast at he
  all_goals split at he <;> norm_num at he
  all_goals first | omega | skip
  all_goals
    have e : (2 - (a + ((4:ℕ):F)) = 2) ↔ a = 2 := by revert a; decide
    first | (have : a = 2 := e.mp (by assumption); simp [this]; omega)
          | (have : a ≠ 2 := mt e.mpr (by assumption); simp [this]; omega)

variable {ι J : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq J]
  {f : Finset ι → F} {m d : ℕ} {D : CopyMap ι J} {U S : Finset J} {a : F}

theorem slice_thin_iff (hs : S ⊆ U) (hu : U.card = m + 2) (a : F) :
    (2^m < (slice U S a).card ∧ 2 * (slice U S a).card < 3 * 2^m) ↔
      (S.card = 4 ∧ a ≠ 2) ∨ 5 ≤ S.card := by
  have h := slice_formula hs a
  rw [hu,pow_add,show (2:ℤ)^2 = 4 by decide,mul_comm _ (4:ℤ)] at h
  have hm : 0 < (2:ℤ)^m := pow_pos (by decide) _
  rcases le_or_gt 5 S.card with hk|hk
  · have e := large_slice hm hk _ h
    have h₁ : 2^m < (slice U S a).card := by exact_mod_cast e.1
    have h₂ : 2 * (slice U S a).card < 3 * 2^m := by exact_mod_cast e.2
    exact iff_of_true ⟨h₁,h₂⟩ (.inr hk)
  · rw [or_iff_left hk.not_ge]
    exact_mod_cast small_slice hm (show S.card ≤ 4 by omega) a h

/-- A structural definition with no polynomial, weight or pivot data. -/
def OneCheck (f : Finset ι → F) (m : ℕ) : Prop :=
  ∃ (D : CopyMap ι (Source ι)) (U S : Finset (Source ι)) (a : F),
    U.card = m + 2 ∧ S ⊆ U ∧ ((S.card = 4 ∧ a ≠ 2) ∨ 5 ≤ S.card) ∧
      Encodes f D U (slice U S a)

theorem Indicator.thin_iff (hf : Indicator f) (hn : Fintype.card ι = d+m) :
    (DegreeLE f d ∧ 2^m < weight f ∧ 2 * weight f < 3 * 2^m) ↔ OneCheck f m := by
  constructor
  · rintro ⟨hd,lo,hi⟩
    obtain ⟨D,U,S,a,hu,hs,he⟩ := hf.thin_slice hn hd lo hi
    refine ⟨D,U,S,a,hu,hs,(slice_thin_iff hs hu a).mp ?_,he⟩
    rw [← he.card]
    exact ⟨lo,hi⟩
  · rintro ⟨D,U,S,a,hu,hs,hk,he⟩
    exact ⟨he.slice_degree hf hu hn, by rw [he.card]; exact (slice_thin_iff hs hu a).mpr hk⟩

end Mettapedia.Combinatorics.WitnessRigidity
