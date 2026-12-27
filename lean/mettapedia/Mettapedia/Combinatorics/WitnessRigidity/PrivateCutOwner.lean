import Mettapedia.Combinatorics.WitnessRigidity.ProofPullbackPermutation

/-!
# When a whole set of private witnesses has a unique surviving line
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PrivateCut
open Finset Mettapedia.Combinatorics.WitnessRigidity.Comparison Mettapedia.Combinatorics.WitnessRigidity.ProofPullback
open scoped Classical

variable {X Y : Type*} {m n : ℕ} {F : Source X Y m} {D : ℕ → Test X Y}

noncomputable section

def covers (D : ℕ → Test X Y) (s : Finset ℕ) :=
  ∀ x y, ∃ j ∈ s, ¬D j x y

def full (F : Source X Y m) (D : ℕ → Test X Y) (i : Fin m) (j : ℕ) :=
  ∀ x y, exclusive F i x y → ¬D j x y

def narrow (F : Source X Y m) (D : ℕ → Test X Y) (r : ℕ) :=
  ∀ j, j < r → ∀ i k, full F D i j → full F D k j → i = k

def alone (F : Source X Y m) (D : ℕ → Test X Y) (s : Finset ℕ)
    (i : Fin m) (j : ℕ) :=
  j ∈ s ∧ ∀ x y, exclusive F i x y → ∀ l ∈ s, ¬D l x y → l = j

def secure (F : Source X Y m) (D : ℕ → Test X Y) (s : Finset ℕ) :=
  univ.filter (fun i => ∃ j, alone F D s i j)

variable {r j : ℕ} {s : Finset ℕ} {i : Fin m}

theorem alone.full_line (h : alone F D s i j) (c : covers D s) : full F D i j := by
  intro x y g
  obtain ⟨l,e,t⟩ := c x y
  exact h.2 x y g _ e t ▸ t

theorem charge (a : narrow F D r) {T : Finset (Fin m)} (early : ∀ j ∈ s, j < r)
    (h : ∀ i ∈ T, ∃ j ∈ s, full F D i j) : #T ≤ #s := by
  let f (i : Fin m) := if v : i ∈ T then Classical.choose (h i v) else 0
  have pick (i) (v : i ∈ T) : f i ∈ s ∧ full F D i (f i) := by
    simpa [f,v] using Classical.choose_spec (h i v)
  apply card_le_card_of_injOn f (fun i v => (pick i v).1)
  intro i hi k hk e
  apply a _ (early _ (pick i hi).1) _ _ (pick i hi).2
  rw [e]
  exact (pick k hk).2

theorem secure_le (a : narrow F D r) (early : ∀ j ∈ s, j < r)
    (c : covers D s) : #(secure F D s) ≤ #s := by
  refine charge a early ?_
  intro i hi
  obtain ⟨j,g⟩ := (mem_filter.mp hi).2
  exact ⟨j,g.1,g.full_line c⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.PrivateCut
