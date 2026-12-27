import Mettapedia.Combinatorics.WitnessRigidity.PersistentChoiceRetention

/-!
# Comparison on the same visible schedule and total gate budget

Even when the allocation of fresh negations is adaptive, two-bit
batches use a factor at most four thirds for each additional gate.
Keeping internal signals yields an exponential separation.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PersistentChoice
open Finset Priced RoundCapacity CoverChoice InversionBatches LexChains
open scoped Classical

variable {X Y W Z : Type*} {k g m n : ℕ} {a : List ℕ}

def Fresh (k : ℕ) (b : List Batch) :=
  b.length = 2*k ∧ (∀ t ∈ b, t.bits = 2) ∧ (b.map Batch.gates).sum ≤ k

theorem fresh_bound {b : List Batch} (two : ∀ t ∈ b, t.bits = 2)
    (cost : (b.map Batch.gates).sum ≤ k) :
    budget b * 3^k ≤ 3^b.length * 4^k := by
  induction b generalizing k with
  | nil => simpa using Nat.pow_le_pow_left (show 3 ≤ 4 by decide) k
  | cons t b ih =>
    have bits := two t (by simp)
    have tail : ∀ t ∈ b, t.bits = 2 := fun u hu => two u (List.mem_cons_of_mem _ hu)
    simp only [List.map_cons, List.sum_cons] at cost
    rw [budget_cons, List.length_cons, pow_succ' 3 b.length]
    by_cases zero : t.gates = 0
    · have eq : t = ⟨2,0⟩ := by cases t; simp_all
      rw [eq, no_negations, Nat.mul_assoc, Nat.mul_assoc]
      exact Nat.mul_le_mul_left 3 (ih (k := k) tail (by omega))
    cases k with
    | zero => omega
    | succ k =>
      have cap : t.size ≤ 4 := by simpa [bits] using t.ceiling
      have rem := ih (k := k) tail (by omega)
      rw [pow_succ' 3 k, pow_succ' 4 k]
      calc
        _ ≤ 4 * budget b * (3 * 3^k) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ cap)
        _ = 12 * (budget b * 3^k) := by rw [show 12 = 4*3 by decide]; ac_rfl
        _ ≤ 12 * (3^b.length * 4^k) := Nat.mul_le_mul_left _ rem
        _ = _ := by rw [show 12 = 3*4 by decide]; ac_rfl

theorem fresh_max {b : List Batch} (h : Fresh k b) : budget b ≤ 12^k := by
  have le := fresh_bound h.2.1 h.2.2
  rw [h.1, pow_mul] at le
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (show 0 < 3 by decide) k)
  rw [← mul_pow, show 12 * 3 = 3^2 * 4 by decide, mul_pow]
  exact le

theorem fresh_attained (k : ℕ) : ∃ b, Fresh k b ∧ budget b = 12^k := by
  induction k with
  | zero => exact ⟨[], by simp [Fresh], rfl⟩
  | succ k ih =>
    obtain ⟨b, ⟨len, two, cost⟩, eq⟩ := ih
    refine ⟨⟨2,0⟩ :: ⟨2,1⟩ :: b, ⟨?_, ?_, ?_⟩, ?_⟩
    · simp [len, Nat.mul_succ]
    · intro t ht
      rcases List.mem_cons.mp ht with h | h
      · rw [h]
      rcases List.mem_cons.mp h with h | h
      · rw [h]
      exact two _ h
    · simp only [List.map_cons, List.sum_cons]; omega
    · rw [budget_cons, budget_cons, eq, pow_succ']
      change 3 * (4 * 12^k) = 12 * 12^k
      rw [← Nat.mul_assoc]

theorem fresh_iff (C : W → X → Prop) (s : Finset W) (k : ℕ) :
    InversionBatches.Selects C s Set.Finite (Fresh k) ↔
      ∃ t ⊆ s, Represents C s t ∧ t.card < 12^k := by
  rw [InversionBatches.finite_iff (fun _ h => h)]
  constructor
  · rintro ⟨b,hb,t,sub,rep,size⟩
    exact ⟨t,sub,rep,size.trans_le (fresh_max hb)⟩
  obtain ⟨b,hb,eq⟩ := fresh_attained k
  exact fun h => ⟨b,hb,eq.symm ▸ h⟩

theorem retained (C : W → X → Prop) (s : Finset W) (k : ℕ)
    (small : ∃ t ⊆ s, Represents C s t ∧ 2*t.card < 16^k) :
    Solves C s (fun _ => True) (Early (List.replicate (2*k) 2) k) := by
  obtain ⟨t,sub,rep,size⟩ := small
  exact (early_threshold _ _ (fun _ _ => True.intro)).mpr
    ⟨t,sub,rep,Nat.lt_of_mul_lt_mul_left (size.trans_le (half k))⟩

theorem pow_gap (k : ℕ) (large : 3 ≤ k) : 2*12^k < 16^k := by
  induction k, large using Nat.le_induction with
  | base => decide
  | succ k _ ih =>
    rw [pow_succ, pow_succ, ← Nat.mul_assoc]
    omega

/-- Each request accepts only its own name. The absence outcome
forces a strict comparison with the size of the menu. -/
theorem separates (k : ℕ) (large : 3 ≤ k) :
    let s := (univ : Finset (Fin (12^k)))
    Solves Eq s (fun _ => True) (Early (List.replicate (2*k) 2) k) ∧
      ¬InversionBatches.Selects Eq s Set.Finite (Fresh k) := by
  intro s
  have num : s.card = 12^k := by simp [s]
  constructor
  · apply retained
    exact ⟨s, Subset.refl _, fun w hw _ e => ⟨w, hw, e⟩, by rw [num]; exact pow_gap k large⟩
  rw [fresh_iff]
  rintro ⟨t,sub,rep,lt⟩
  have eq : s ⊆ t := by
    intro w hw
    obtain ⟨u, hu, rfl⟩ := rep w hw w rfl
    exact hu
  exact lt.not_ge (num.ge.trans (card_le_card eq))

end Mettapedia.Combinatorics.WitnessRigidity.PersistentChoice
