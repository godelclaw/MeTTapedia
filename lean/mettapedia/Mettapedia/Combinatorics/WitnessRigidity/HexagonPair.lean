import Mettapedia.Combinatorics.WitnessRigidity.HexagonShape

/-!
# Local singleton and pair witnesses
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Hexagon

open Lift

open Routing

theorem blank_accepts {h : F} (b : Bit h) : Accepts h 0 := by
  apply (shape h _ b).mpr
  refine ⟨fun _ => .inl rfl,?_⟩
  rcases b with b|b
  · exact .inl ⟨b,.inl (fun _ => rfl)⟩
  exact .inr ⟨b,.inl ⟨fun _ => rfl,fun _ => rfl⟩⟩

theorem singleton_accepts (i : Cell) (v : F) (e : Bit v) :
    Accepts 0 (Pi.single i v) := by
  apply (shape _ _ (.inl rfl)).mpr
  refine ⟨fun j => ?_,.inl ⟨rfl,?_⟩⟩
  · rw [Pi.single_apply]; split
    · exact e
    exact .inl rfl
  rcases i with ⟨_|_,i⟩
  · exact .inr (.inl (fun j => by simp))
  exact .inl (fun j => by simp)

def cross (i j : Cell) (a b : F) : F :=
  if i.1 = j.1 then 0 else a*b

theorem cross_bit (i j : Cell) {a b : F} (e : Bit a) (f : Bit b) : Bit (cross i j a b) := by
  rcases e with rfl|rfl <;> rcases f with rfl|rfl <;> simp [cross,Bit]
  tauto

theorem pair_accepts (i j : Cell) (ne : i ≠ j) {a b : F} (e : Bit a) (f : Bit b) :
    Accepts (cross i j a b) (Pi.single i a + Pi.single j b) := by
  rcases e with rfl|rfl
  · simpa [cross] using singleton_accepts j b f
  rcases f with rfl|rfl
  · simpa [cross] using singleton_accepts i 1 (.inr rfl)
  apply (shape _ _ (cross_bit _ _ (.inr rfl) (.inr rfl))).mpr
  refine ⟨fun k => ?_,?_⟩
  · by_cases eq : k = i
    · subst k; simp [ne,Bit]
    simp [Pi.single_apply,eq,Bit]; tauto
  rcases i with ⟨s,i⟩
  rcases j with ⟨t,j⟩
  cases s <;> cases t
  · exact .inl ⟨rfl,.inr (.inl (fun l => by simp))⟩
  · right
    refine ⟨rfl,.inr ?_⟩
    fin_cases i <;> fin_cases j <;> decide
  · right
    refine ⟨rfl,.inr ?_⟩
    fin_cases i <;> fin_cases j <;> decide
  exact .inl ⟨rfl,.inl (fun l => by simp)⟩

end Hexagon
end Mettapedia.Combinatorics.WitnessRigidity
