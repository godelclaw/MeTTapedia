import Mettapedia.Combinatorics.WitnessRigidity.CommonPhaseIntervals

/-!
# The individual turns of a binary digit in an integer interval
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CommonPhase
open Finset InversionBatches SharedNot GateBudget DisjunctionCost NestedCost
open scoped Classical

variable {X Y Z : Type*}

noncomputable section

variable {a b d i j t k : ℕ}

def turns (a b i : ℕ) := {t : ℕ | a < t ∧ t ≤ b ∧ 2^i ∣ t}
def digit (i t : ℕ) := t / 2^i % 2

theorem turn_iff (h : a < t) (h' : t ≤ b) :
    t ∈ turns a b i ↔ digit i (t-1) ≠ digit i t := by
  have hp : 0 < 2^i := pow_pos (by decide) _
  have hs := Nat.div_le_div_right (c := 2^i) (Nat.sub_le t 1)
  have he : t / 2^i ≤ (t-1) / 2^i + 1 := by
    have hu := (Nat.div_lt_iff_lt_mul hp).mp (show (t-1)/2^i < (t-1)/2^i + 1 by omega)
    rw [← Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul hp,Nat.succ_mul]
    omega
  change _ ∧ _ ∧ _ ↔ _
  unfold digit
  constructor
  · intro hn
    have := (Nat.div_lt_div_right hp.ne' hn.2.2).mpr (show t-1 < t by omega)
    omega
  · intro hn
    refine ⟨h,h',?_⟩
    have hh := Nat.div_mul_le_self t (2^i)
    have ht := (Nat.div_lt_iff_lt_mul hp).mp (show (t-1)/2^i < t/2^i by omega)
    exact ⟨t/2^i,by rw [mul_comm]; omega⟩

theorem turns_anti (h : i ≤ j) : turns a b j ⊆ turns a b i :=
  fun _ ht => ⟨ht.1,ht.2.1,dvd_trans (Nat.pow_dvd_pow _ h) ht.2.2⟩

theorem before (h : jump (d+1) a ≤ b) : jump d a ≤ b := by
  rw [jump_iff] at h
  cases d with
  | zero =>
    simp only [pow_zero,Nat.div_one] at h
    rw [jump_zero]
    omega
  | succ d =>
    rw [jump_iff]
    rw [pow_succ,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul] at h
    omega

theorem earlier (h : i ≤ j) (hj : jump j a ≤ b) : jump i a ≤ b := by
  induction h with
  | refl => exact hj
  | step _ ih => exact ih (before hj)

theorem separate (h : jump (i+1) a ≤ b) :
    (turns a b (i+1)).Nonempty ∧ ∃ t ∈ turns a b i, t ∉ turns a b (i+1) := by
  rw [jump_iff] at h
  have hp : 0 < 2^i := pow_pos (by decide) _
  have ha (s : ℕ) (hl : a / 2^i < s) (hu : s ≤ b / 2^i) :
      s * 2^i ∈ turns a b i :=
    ⟨(Nat.div_lt_iff_lt_mul hp).mp hl,(Nat.le_div_iff_mul_le hp).mp hu,Nat.dvd_mul_left _ _⟩
  have hb (s : ℕ) (hs : s * 2^i ∈ turns a b i) :
      s * 2^i ∈ turns a b (i+1) ↔ 2 ∣ s := by
    change _ ∧ _ ∧ _ ↔ _
    rw [pow_succ,mul_comm (2^i),Nat.mul_dvd_mul_iff_right hp]
    exact ⟨fun h => h.2.2,fun h => ⟨hs.1,hs.2.1,h⟩⟩
  have h₁ := ha (a / 2^i + 1) (by omega) (by omega)
  have h₂ := ha (a / 2^i + 2) (by omega) (by omega)
  by_cases h' : 2 ∣ (a / 2^i + 1)
  · exact ⟨⟨_,(hb _ h₁).mpr h'⟩,_,h₂,fun h => (show ¬ 2 ∣ (a / 2^i + 2) by omega)
      ((hb _ h₂).mp h)⟩
  exact ⟨⟨_,(hb _ h₂).mpr (by omega)⟩,_,h₁,fun h => h' ((hb _ h₁).mp h)⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.CommonPhase
