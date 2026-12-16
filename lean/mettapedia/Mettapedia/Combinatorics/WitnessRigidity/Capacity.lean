import Mettapedia.Combinatorics.WitnessRigidity.RankSpectrum

/-!
# A dimension bound by adaptive observation

A bit separating two solutions is independent of every row as a
linear functional. Condition on that bit and recurse. This proves an
upper bound on the number of solutions and handles the degenerate
ranks at either end of the spectrum.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J]
  {a : J → ι → F} {b : J → F} {n r w : ℕ}

omit [DecidableEq ι] in
theorem rows_le (ha : LinearIndependent F a) : Fintype.card J ≤ Fintype.card ι := by
  classical
  have he : Function.Injective (fun c : J → F => ∑ j, c j • a j) := by
    exact fun _ _ h => funext (Fintype.linearIndependent_iffₛ.mp ha _ _ h)
  have hc := Fintype.card_le_of_injective _ he
  rw [Fintype.card_fun,Fintype.card_fun] at hc
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < Fintype.card F)).mp hc

def observe (a : J → ι → F) (i : ι) : Option J → ι → F
  | none => fun l => if l = i then 1 else 0
  | some j => a j

def assign (b : J → F) (v : F) : Option J → F
  | none => v
  | some j => b j

omit [Fintype ι] in
theorem observed_truth (i : ι) (v : F) (x : Finset ι) :
    system (observe a i) (assign b v) x ≠ 0 ↔
      system a b x ≠ 0 ∧ bit F i x = v := by
  rw [system_truth,system_truth]
  constructor
  · intro h
    exact ⟨fun j => h (some j),by simpa [observe,assign,bit] using h none⟩
  · rintro ⟨h,hb⟩ (_|j)
    · simpa [observe,assign,bit] using hb
    · exact h j

omit [Fintype ι] in
theorem observed_independent (ha : LinearIndependent F a) {x y : Finset ι}
    (hx : system a b x ≠ 0) (hy : system a b y ≠ 0) {i : ι}
    (hi : bit F i x ≠ bit F i y) : LinearIndependent F (observe a i) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have he (z) (hz : system a b z ≠ 0) :
      c none * bit F i z + ∑ j, c (some j) * b j = 0 := by
    have := row_relation hc z
    rw [Fintype.sum_option] at this
    simpa [observe,bit,(system_truth a b z).mp hz] using this
  have h₀ : c none = 0 := by
    have eq := add_right_cancel ((he x hx).trans (he y hy).symm)
    exact (mul_eq_mul_left_iff.mp eq).resolve_left hi
  rw [Fintype.sum_option,h₀,zero_smul,zero_add] at hc
  rintro (_|j)
  · exact h₀
  · exact Fintype.linearIndependent_iff.mp ha (fun k => c (some k)) hc j

theorem observed_weight (a : J → ι → F) (b : J → F) (i : ι) :
    weight (system a b) = weight (system (observe a i) (assign b 0)) +
      weight (system (observe a i) (assign b 1)) := by
  simp only [weight,card_filter,observed_truth]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rcases bit_eq_zero_or_one F i x with h|h <;> simp [h]

theorem separating_bit (ha : LinearIndependent F a)
    (hw : ¬ weight (system a b) ≤ 1) : ∃ i, LinearIndependent F (observe a i) := by
  unfold weight at hw
  rw [card_le_one] at hw
  push Not at hw
  obtain ⟨x,hx,y,hy,hn⟩ := hw
  have hne : ¬ ∀ i, bit F i x = bit F i y := fun h => hn (ext_bit h)
  obtain ⟨i,hi⟩ := not_forall.mp hne
  exact ⟨i,observed_independent ha (mem_filter.mp hx).2 (mem_filter.mp hy).2 hi⟩

theorem system_capacity (ha : LinearIndependent F a) (b : J → F)
    {m : ℕ} (hm : Fintype.card ι ≤ Fintype.card J + m) :
    weight (system a b) ≤ 2^m := by
  induction m generalizing J with
  | zero =>
    rw [pow_zero]
    by_contra hn
    obtain ⟨i,h⟩ := separating_bit ha hn
    have := rows_le h
    rw [Fintype.card_option] at this
    omega
  | succ k ih =>
    by_cases hw : weight (system a b) ≤ 1
    · exact hw.trans Nat.one_le_two_pow
    obtain ⟨i,h⟩ := separating_bit ha hw
    have he : Fintype.card ι ≤ Fintype.card (Option J) + k := by
      rw [Fintype.card_option]
      omega
    rw [observed_weight a b i,pow_succ,mul_two]
    exact Nat.add_le_add (ih h _ he) (ih h _ he)

theorem RankWeight.capacity (h : RankWeight n r w) : r ≤ n ∧ w ≤ 2^(n-r) := by
  obtain ⟨I,K,hI,hK,A,B,rfl,rfl,ha,rfl⟩ := h
  classical
  have he := rows_le ha
  exact ⟨he,system_capacity ha B (by omega)⟩

theorem RankWeight.no_rows (h : RankWeight n 0 w) : w = 2^n := by
  obtain ⟨I,K,hI,hK,A,B,rfl,hk,_,rfl⟩ := h
  have : IsEmpty K := Fintype.card_eq_zero_iff.mp hk
  simp [system_weight]

end Mettapedia.Combinatorics.WitnessRigidity
