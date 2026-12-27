import Mettapedia.Combinatorics.WitnessRigidity.ForestCutCircuit

/-!
# Products over alternating edges of a path
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ForestCut
open Finset DynamicCover Profile Priced SpokeFit MenuForce BinaryGrid
open scoped Classical

variable {V : Type*} {E : V → V → Prop} {s : Finset V}

variable {K : Type*} [Field K] {l : List V} {y : V → Colour}

def pairs (K : Type*) [Field K] : List V → (V → Colour) → K
  | [],_ => 1
  | [_],_ => 0
  | i::j::t,z => neq K (z i) (z j) * pairs K t z

theorem on_pairs (zero : (2:K) = 0) (nd : l.Nodup) : On l.toFinset (pairs K l) := by
  induction l using List.twoStepInduction with
  | nil => simpa [pairs] using (BinaryGrid.unit (V := V) (K := K))
  | singleton i =>
    exact ⟨fun _ _ _ => (add_zero _).symm,fun _ _ _ _ => rfl⟩
  | cons_cons i j t ih _ =>
    simp only [List.nodup_cons,List.mem_cons,not_or] at nd
    have d : Disjoint ({i,j} : Finset V) t.toFinset := by simp [nd.1.2,nd.2.1]
    have h := (pair zero nd.1.1).mul (ih nd.2.2) d
    rw [show ({i,j} : Finset V) ∪ t.toFinset = (i::j::t).toFinset by ext; simp] at h
    exact h

theorem pairs_one (K : Type*) [Field K] (path : l.IsChain E)
    (even : l.length % 2 = 0) (good : Proper E y) : pairs K l y = 1 := by
  induction l using List.twoStepInduction with
  | nil => rfl
  | singleton _ => simp at even
  | cons_cons i j t ih _ =>
    have edge := (List.isChain_cons_cons.mp path).1
    simp only [List.length_cons] at even
    have e : pairs K t y = 1 := ih path.tail.tail (by omega)
    simp [pairs,neq,e,(good i j edge).symm]

theorem pairs_congr {z : V → Colour} (eq : ∀ i ∈ l, z i = y i) :
    pairs K l z = pairs K l y := by
  induction l using List.twoStepInduction with
  | nil => rfl
  | singleton _ => rfl
  | cons_cons i j t ih _ =>
    rw [pairs,pairs,eq i (by simp),eq j (by simp),ih (fun u hu => eq u (by simp [hu]))]

theorem alternate (a b c : Colour) (ha : a ≠ 2) (hb : b ≠ 2)
    (hc : c ≠ 2) (ne : a ≠ b) : a = c ↔ b ≠ c := by decide +revert

theorem parity (proper : Proper E y) (two : ∀ i, y i ≠ 2) (a z : V)
    (path : ((a::l)++[z]).IsChain E) :
    (a::l).length % 2 = 0 ↔ y a = y z := by
  induction l generalizing a with
  | nil =>
    have e : E a z := (List.isChain_cons_cons.mp path).1
    simp [proper a z e]
  | cons b l ih =>
    have e : E a b := (List.isChain_cons_cons.mp path).1
    rw [alternate _ _ _ (two a) (two b) (two z) (proper _ _ e),Ne,← ih b path.tail]
    simp only [List.length_cons]
    omega

end Mettapedia.Combinatorics.WitnessRigidity.ForestCut
