import Mettapedia.Combinatorics.WitnessRigidity.PrefixParity
import Mettapedia.Combinatorics.WitnessRigidity.LabelReserve

/-!
# Formula size for fixed tests on the witness
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PrefixFormula
open Finset CrossRead LabelCover
open scoped Classical

noncomputable section

open Form

variable {Y L : Type*}

def Test (n : ℕ) (P : Bits Y → Prop) :=
  ∃ a : Form Y Bool, a.size ≤ n ∧ ∀ y, a.eval id y = true ↔ P y

theorem all_test {n : ℕ} (S : Finset L) {P : L → Bits Y → Prop}
    (h : ∀ i ∈ S, Test n (P i)) :
    Test (1 + S.card * (n+1)) (fun y => ∀ i ∈ S, P i y) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨bit true,by simp [size],by simp [eval]⟩
  | @insert i S hi ih =>
    obtain ⟨a,ha,ea⟩ := h i (mem_insert_self _ _)
    obtain ⟨b,hb,eb⟩ := ih (fun j hj => h j (mem_insert_of_mem hj))
    refine ⟨meet a b,?_,?_⟩
    · rw [size,card_insert_of_notMem hi,add_mul]
      omega
    · simp [eval,ea,eb]

theorem any_test {n : ℕ} (S : Finset L) {P : L → Bits Y → Prop}
    (h : ∀ i ∈ S, Test n (P i)) :
    Test (1 + S.card * (n+1)) (fun y => ∃ i ∈ S, P i y) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨bit false,by simp [size],by simp [eval]⟩
  | @insert i S hi ih =>
    obtain ⟨a,ha,ea⟩ := h i (mem_insert_self _ _)
    obtain ⟨b,hb,eb⟩ := ih (fun j hj => h j (mem_insert_of_mem hj))
    refine ⟨join a b,?_,?_⟩
    · rw [size,card_insert_of_notMem hi,add_mul]
      omega
    · simp [eval,ea,eb]

theorem digit_test {n : ℕ} (a : Form Y Bool) (ha : a.size + 1 ≤ n) (v : Fin 2) :
    Test n (fun y => digit (a.eval id y) = v) := by
  have : v = 0 ∨ v = 1 := by omega
  rcases this with rfl|rfl
  · refine ⟨neg a,ha,fun y => ?_⟩
    rw [eval]
    dsimp only
    cases a.eval id y <;> decide
  · refine ⟨a,by omega,fun y => ?_⟩
    dsimp only
    cases a.eval id y <;> decide

variable [Fintype Y]

theorem equal_test (d : Bits Y) :
    Test (1 + Fintype.card Y * 3) (fun y => y = d) := by
  have h (i : Y) (_ : i ∈ (univ : Finset Y)) :
      Test 2 (fun y => digit (y i) = digit (d i)) :=
    digit_test (atom i) (by simp [size]) _
  have g := all_test (P := fun i y => digit (y i) = digit (d i)) univ h
  simpa [digit_injective.eq_iff,funext_iff] using g

abbrev Alphabet (L : Type*) := L → Fin 2

theorem label_bit_test {k : ℕ} (hk : Fintype.card Y ≤ 2^k)
    (w : Seed Y (Alphabet L)) (a : Alphabet L) (i : L) :
    Test (3*4^k-1) (fun y => label w y i = a i) := by
  obtain ⟨f,hf,ef⟩ := linear_bit k hk (fun j => w.2 j i)
  obtain ⟨b,hb,eb⟩ := digit_test (n := 3*4^k-1) f (by omega) (a i - w.1 i)
  refine ⟨b,hb,fun y => ?_⟩
  simp only [eb,ef]
  rw [eq_sub_iff_add_eq,add_comm]
  unfold label
  simp only [Pi.add_apply,Finset.sum_apply]
  simp [ite_apply]

def label_size (m k : ℕ) := 1 + m * (3 * 4^k)

theorem label_test [Fintype L] {k : ℕ} (hk : Fintype.card Y ≤ 2^k)
    (w : Seed Y (Alphabet L)) (a : Alphabet L) :
    Test (label_size (Fintype.card L) k) (fun y => label w y = a) := by
  have ht := all_test (P := fun i y => label w y i = a i) univ
    (fun i _ => label_bit_test hk w a i)
  have he : 3*4^k-1+1 = 3*4^k := Nat.sub_add_cancel (Nat.succ_le_of_lt (by positivity))
  simpa [label_size,he,funext_iff] using ht

theorem membership [Fintype L] {k : ℕ} (hk : Fintype.card Y ≤ 2^k)
    (w : Seed Y (Alphabet L)) {S : Finset (Alphabet L)} (hs : S.card ≤ 100) :
    Test (1 + 100 * (label_size (Fintype.card L) k + 1)) (fun y => label w y ∈ S) := by
  obtain ⟨f,hf,ef⟩ := any_test (P := fun a y => label w y = a) S
    (fun a _ => label_test hk w a)
  exact ⟨f,hf.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hs) _),by simpa using ef⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.PrefixFormula
