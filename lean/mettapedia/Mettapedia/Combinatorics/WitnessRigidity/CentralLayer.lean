import Mettapedia.Combinatorics.WitnessRigidity.Layer

/-!
# Outside characteristics two and three the excluded layer is central

For a central layer on at most eight bits no other layer has the
same residue, even in characteristic five. The support description
therefore uses ordinary integer counts independent of the field.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {ι K : Type*} [DecidableEq ι] [Field K] [DecidableEq K]
  {g h : Finset ι → K} {S Y z : Finset ι} {i j k : ι}

variable {L : Layer ι}

def Layer.Central (L : Layer ι) : Prop :=
  3 ≤ L.active.card ∧ L.active.card ≤ 8 ∧
  L.active.card ≤ 2*L.level+1 ∧ 2*L.level ≤ L.active.card+1

omit [DecidableEq ι] [DecidableEq K] in
theorem Layer.center_unique (L : Layer ι) {t : ℕ} (ht : 2*t ≤ L.active.card+1)
    (ht' : L.active.card ≤ 2*t+1) (hs : L.active.card ≤ 8)
    (h₂ : (2:K) ≠ 0) (h₃ : (3:K) ≠ 0)
    {j : ℕ} (hj : j ≤ L.active.card) (he : (j:K) = t) : j = t := by
  rcases lt_trichotomy j t with h|h|h
  · exfalso
    apply cast_small h₂ h₃ (by omega : 0 < t-j) (by omega)
    rw [Nat.cast_sub h.le,he,sub_self]
  · exact h
  · exfalso
    apply cast_small h₂ h₃ (by omega : 0 < j-t) (by omega)
    rw [Nat.cast_sub h.le,he,sub_self]

omit [DecidableEq K] in
theorem Layer.Central.zero_iff (c : L.Central) (h₂ : (2:K) ≠ 0) (h₃ : (3:K) ≠ 0)
    (z : Finset ι) : L.score K z = 0 ↔ L.count z = L.level := by
  rw [score,sub_eq_zero]
  exact ⟨L.center_unique c.2.2.2 c.2.2.1 c.2.1 h₂ h₃ (L.count_le _),fun h => by rw [h]⟩

omit [DecidableEq ι] in
private theorem central_of_hit (L : Layer ι) (lo : 3 ≤ L.active.card)
    (hi : L.active.card ≤ 8) (h₂ : (2:K) ≠ 0) (h₃ : (3:K) ≠ 0)
    (ht : 0 < visits (1 - (L.level:K)) (L.active.card/2) +
      visits (1 - (L.level:K)) ((L.active.card+1)/2)) : L.Central := by
  have he (t : ℕ) (a : 2*t ≤ L.active.card+1) (b : L.active.card ≤ 2*t+1)
      (h : 0 < visits (1 - (L.level:K)) t) : L.Central := by
    have hc : (L.level:K) = t := by
      unfold visits at h
      split at h
      · rename_i eq
        linear_combination -eq
      · omega
    exact ⟨lo,hi,by rw [L.center_unique a b hi h₂ h₃ L.le hc]; exact b,
      by rw [L.center_unique a b hi h₂ h₃ L.le hc]; exact a⟩
  by_cases h : 0 < visits (1 - (L.level:K)) (L.active.card/2)
  · exact he _ (by omega) (by omega) h
  · exact he ((L.active.card+1)/2) (by omega) (by omega) (by omega)

theorem Layer.central (L : Layer ι) (hs : L.active ⊆ S)
    (lo : 3 ≤ L.active.card) (hi : L.active.card ≤ 8)
    (h₂ : (2:K) ≠ 0) (h₃ : (3:K) ≠ 0)
    (hl : 2^S.card < 2 * nonroots S (L.score K))
    (hu : 4 * nonroots S (L.score K) < 3 * 2^S.card) : L.Central := by
  obtain ⟨k,hk⟩ : ∃ k, L.active.card = k+1 := ⟨L.active.card-1,by omega⟩
  have hm := card_le_card hs
  have he := L.root_count hs K
  have hp : (2:ℕ)^(S.card - L.active.card)*2^k*2 = 2^S.card := by
    rw [mul_assoc,← pow_succ,← hk,← pow_add,Nat.sub_add_cancel hm]
  let a := 1 - (L.level:K)
  let w := Pascal.total (visits a) (k+1) 0
  have hr : 2^(S.card - L.active.card)*w + nonroots S (L.score K) = 2^S.card := by
    unfold w; rwa [← hk]
  have h₀ : 2^k < 2*w := by
    apply Nat.lt_of_mul_lt_mul_left (a := 2^(S.card-L.active.card))
    rw [mul_left_comm]; omega
  have h₁ : w < 2^k := by
    apply Nat.lt_of_mul_lt_mul_left (a := 2^(S.card-L.active.card))
    omega
  apply central_of_hit L lo hi h₂ h₃
  rw [hk]
  exact (Pascal.central_hit (visits_spaced a h₂ h₃) h₀ h₁).2

end Mettapedia.Combinatorics.WitnessRigidity
