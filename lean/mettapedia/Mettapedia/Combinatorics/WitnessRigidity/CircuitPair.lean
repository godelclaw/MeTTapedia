import Mettapedia.Combinatorics.WitnessRigidity.CircuitQueries

/-!
# A pair of bits requires only one trit query for parity
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Circuit

open Observation

variable {J R B : Type*} [Fintype J] [Fintype R] [Fintype B]
  [DecidableEq J] [DecidableEq R] [DecidableEq B]

abbrev Slots (J R : Type*) := (J × Bool) ⊕ R
abbrev Word (B J R : Type*) := Finset (B × Slots J R)

def probe (i : B × J) (x : Word B J R) :=
  digit F i.1 (.inl (i.2,true)) x + digit F i.1 (.inl (i.2,false)) x

def answers (b : B) (x : Word B J R) := ∏ j : J, if probe (b,j) x = 0 then (-1:F) else 1

omit [Fintype J] [Fintype R] [Fintype B] in
theorem probe_cost (i : B × J) :
    (probe (R := R) i) ∈ power (bits F id) 1 := by
  have t (j : Slots J R) : digit F i.1 j ∈ power (bits F id) 1 := by
    obtain ⟨g,h,u⟩ := digit_cost (K := F) i.1 j
    rwa [← show g = digit F i.1 j from funext fun x => u x (Set.mem_univ _)]
  exact (power (bits F id) 1).add_mem (t (.inl (i.2,true))) (t (.inl (i.2,false)))

theorem paired (b : B) (x : Word B J R) :
    target (byRow (-1:F)) id b x =
      answers b x * ∏ j : R, digit F b (.inr j) x := by
  rw [row_eval,Fintype.prod_sum_type,Fintype.prod_prod_type]
  congr 1
  apply prod_congr rfl
  intro j _
  rw [Fintype.prod_bool]
  have calc2 : ∀ i j : F, (i = 1 ∨ i = -1) → (j = 1 ∨ j = -1) →
      i*j = if i+j = 0 then -1 else 1 := by decide
  apply calc2 <;> unfold digit <;> split <;> simp

omit [Fintype B] in
theorem last {A : Set (Word B J R)}
    (same : ∀ i : B × J, ∀ x ∈ A, ∀ y ∈ A, probe i x = probe i y) (b : B) :
    Fits (bits F id) A (Fintype.card R)
      (fun x => answers b x * ∏ j : R, digit F b (.inr j) x) := by
  by_cases h : A.Nonempty
  swap
  · exact ⟨_,constant 0,fun _ e => False.elim (h ⟨_,e⟩)⟩
  obtain ⟨x,hx⟩ := h
  have a : Fits (bits F id) A 0 (answers b) := by
    apply (fits (constant (answers b x))).congr
    intro y hy
    exact prod_congr rfl fun j _ => by rw [same (b,j) x hx y hy]
  have rem := Fits.prod univ (fun j : R => digit F b (Sum.inr j : Slots J R))
    (fun _ => 1) (V := bits F id) (S := A) (by
      intro j _
      obtain ⟨g,h,e⟩ := digit_cost (K := F) b (Sum.inr j : Slots J R)
      exact ⟨_,h,fun y _ => e y (Set.mem_univ _)⟩)
  simpa using a.mul rem

end Circuit
end Mettapedia.Combinatorics.WitnessRigidity
