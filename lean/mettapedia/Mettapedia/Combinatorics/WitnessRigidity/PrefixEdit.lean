import Mettapedia.Combinatorics.WitnessRigidity.PrefixFour

/-!
# Formula tests with bounded additions and exclusions
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PrefixFormula
open Finset CrossRead LabelCover
open scoped Classical

noncomputable section

variable {Y L : Type*} [Fintype Y] {k t : ℕ}

open Form

def finiteSize (n b : ℕ) := 1 + b * ((1+n*3)+1)

def editedSize (n t k : ℕ) :=
  finiteSize n 65536 + fourSize t k + finiteSize n 131072 + 3

def editedRow (n t k : ℕ) := 1 + 100 * (editedSize n t k + 1)

theorem finite_test {b : ℕ} {S : Finset (Bits Y)} (h : S.card ≤ b) :
    Test (finiteSize (Fintype.card Y) b) (fun y => y ∈ S) := by
  obtain ⟨f,hf,ef⟩ := any_test (P := fun i y => y = i) S (fun i _ => equal_test i)
  exact ⟨f,hf.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _),by simpa using ef⟩

variable {w : FourSeed Y (Letter (t+1))} {f : Bits Y → Option L}

theorem edited_test (hk : Fintype.card Y ≤ 2^k) (he : Edited (four w) f) (a : L) :
    Test (editedSize (Fintype.card Y) t k) (fun y => f y = some a) := by
  obtain ⟨b,A,B,ha,hb,h⟩ := he.test a
  obtain ⟨u,hu,eu⟩ := finite_test ha
  obtain ⟨v,hv,ev⟩ := finite_test hb
  obtain ⟨g,hg,eg⟩ := four_test hk w b
  refine ⟨join u (meet g (neg v)),?_,fun y => ?_⟩
  · rw [editedSize,size,size,size];omega
  · have hn : (!v.eval id y) = true ↔ y ∉ B := by
      rw [← show v.eval id y = true ↔ y ∈ B from ev y]
      cases v.eval id y <;> simp
    simp only [eval,Bool.or_eq_true,Bool.and_eq_true,eu,eg,hn,h]

theorem edited_row (hk : Fintype.card Y ≤ 2^k) (he : Edited (four w) f)
    {A : Finset L} (ha : A.card ≤ 100) :
    Test (editedRow (Fintype.card Y) t k) (fun y => f y ∈ A.map Function.Embedding.some) := by
  obtain ⟨v,hv,ev⟩ := any_test (P := fun a y => f y = some a) A
    (fun a _ => edited_test hk he a)
  refine ⟨v,hv.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ ha) _),fun y => ?_⟩
  simp only [ev,mem_map,Function.Embedding.some_apply,eq_comm]

end

end Mettapedia.Combinatorics.WitnessRigidity.PrefixFormula
