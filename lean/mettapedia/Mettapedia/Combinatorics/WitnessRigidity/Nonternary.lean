import Mettapedia.Combinatorics.WitnessRigidity.SignedSpectrum

/-!
# Exactly three intermediate weights outside characteristics two and three

For a fixed degree bound, the attainable ratios strictly between one
and three halves are 5/4, 11/8 and 93/64, requiring n−d
at least 2, 4 and 6 respectively. In characteristic two none occur. The weights here allow arbitrary
nonzero field values. Boolean indicators have the stronger exclusion in
DegreeLE.indicator_gap.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K] [DecidableEq K]
  {f g h : Finset ι → K} {Y y x z : Finset ι} {i j : ι}
variable {m d n k w : ℕ}

theorem walk_limits (a : K) (hk : k ≤ m) (lo : 2^m < w) (hi : 2*w < 3*2^m)
    (he : 2^(m-k) * walk a k + w = 2 * 2^m) :
    2^k < 2 * walk a k ∧ walk a k < 2^k := by
  have hp : 2^(m-k)*2^k = 2^m := by rw [← pow_add,Nat.sub_add_cancel hk]
  constructor
  · by_contra! h
    have hh := Nat.mul_le_mul_left (2^(m-k)) h
    rw [mul_left_comm,hp] at hh
    omega
  · by_contra! h
    have hh := Nat.mul_le_mul_left (2^(m-k)) h
    rw [hp] at hh
    omega

theorem WalkWeight.two_ne (h : WalkWeight K m w) (lo : 2^m < w) (hi : 2*w < 3*2^m) :
    (2:K) ≠ 0 := by
  intro hc
  obtain ⟨k,a,hk,he⟩ := h
  obtain ⟨hl,hu⟩ := walk_limits a hk lo hi he
  rw [walk_two a hc] at hl hu
  unfold good at hl hu
  split at hl <;> simp_all

def MiddleWeights (m w : ℕ) : Prop :=
  (2 ≤ m ∧ 4*w = 5*2^m) ∨ (4 ≤ m ∧ 8*w = 11*2^m) ∨ (6 ≤ m ∧ 64*w = 93*2^m)

theorem WalkWeight.middle (h : WalkWeight K m w) (h₃ : (3:K) ≠ 0)
    (lo : 2^m < w) (hi : 2*w < 3*2^m) : MiddleWeights m w := by
  obtain ⟨k,a,hk,he⟩ := h
  obtain ⟨hl,hu⟩ := walk_limits a hk lo hi he
  have hp : 2^(m-k)*2^k = 2^m := by rw [← pow_add,Nat.sub_add_cancel hk]
  unfold MiddleWeights
  rcases walk_class a h₃ hl hu with ⟨rfl,e⟩|⟨rfl,e⟩|⟨rfl,e⟩|⟨rfl,e⟩|⟨rfl,e⟩|⟨rfl,e⟩
  all_goals rw [e] at he
  all_goals norm_num at hp
  all_goals omega

theorem central_examples (h₂ : (2:K) ≠ 0) (h₃ : (3:K) ≠ 0) :
    walk (0:K) 2 = 3 ∧ walk (-1:K) 4 = 10 ∧ walk (-2:K) 6 = 35 := by
  have h (k : ℕ) : visits (1-(k:K)) k = 1 := by simp [visits]
  constructor
  · have hs : visits (0:K) 1 = 1 := by simpa using h 1
    have h₀ := visits_spaced (0:K) h₂ h₃ 0
    simp only [walk,Pascal.total,Nat.reduceAdd] at h₀ ⊢
    omega
  constructor
  · have hs : visits (-1:K) 2 = 1 := by
      convert h 2 using 2
      norm_num
    have h₀ := visits_spaced (-1:K) h₂ h₃ 0
    have h₁ := visits_spaced (-1:K) h₂ h₃ 1
    simp only [walk,Pascal.total,Nat.reduceAdd] at h₀ h₁ ⊢
    omega
  · have hs : visits (-2:K) 3 = 1 := by
      convert h 3 using 2
      norm_num
    have h₀ := visits_spaced (-2:K) h₂ h₃ 0
    have h₃' := visits_spaced (-2:K) h₂ h₃ 3
    simp only [walk,Pascal.total,Nat.reduceAdd] at h₀ h₃' ⊢
    omega

theorem MiddleWeights.attain (h : MiddleWeights m w) (h₂ : (2:K) ≠ 0) (h₃ : (3:K) ≠ 0) :
    WalkWeight K m w := by
  obtain ⟨a,b,c⟩ := central_examples h₂ h₃
  rcases h with ⟨hl,h⟩|⟨hl,h⟩|⟨hl,h⟩
  · refine ⟨2,0,hl,?_⟩
    rw [a]
    have := congrArg (fun t => (2:ℕ)^t) (Nat.sub_add_cancel hl)
    rw [pow_add] at this
    norm_num at this
    omega
  · refine ⟨4,-1,hl,?_⟩
    rw [b]
    have hp : 2^(m-4)*16 = 2^m := by
      rw [show (16:ℕ) = 2^4 by decide,← pow_add,Nat.sub_add_cancel hl]
    omega
  · refine ⟨6,-2,hl,?_⟩
    rw [c]
    have hp : 2^(m-6)*64 = 2^m := by
      rw [show (64:ℕ) = 2^6 by decide,← pow_add,Nat.sub_add_cancel hl]
    omega

theorem nonternary_spectrum (K : Type*) [Field K] [DecidableEq K]
    (hc : (3:K) ≠ 0) (hn : Fintype.card ι = d+m)
    (hd : 0 < d) (lo : 2^m < w) (hi : 2*w < 3*2^m) :
    (∃ f : Finset ι → K, DegreeLE f d ∧ weight f = w) ↔
      (2:K) ≠ 0 ∧ MiddleWeights m w := by
  rw [signed_spectrum K hn hd lo hi]
  exact ⟨fun h => ⟨h.two_ne lo hi,h.middle hc lo hi⟩,fun h => h.2.attain h.1 hc⟩

end Mettapedia.Combinatorics.WitnessRigidity
