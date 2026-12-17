import Mettapedia.Combinatorics.WitnessRigidity.HexagonCombined

/-!
# Soundness on all inputs and completeness for a linear weight
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Hexagon

open Lift

open Routing
variable {G B D L H : Type*} [Fintype D] [DecidableEq D]
  (e : G × B ≃ H × Cell) (f : G → D → L)

theorem combined_eq (x y : Vec (G × B)) (t : F) (z : Pack H) (a : Vec (Aux G B D L)) :
    combined e f (x,y,t,z,a) = 0 ↔
      (t = 0 ∧ a = 0 ∧ check e (marks x y) z = 0) ∨
      (t = 1 ∧ z = 0 ∧ Routing.system f (x,y,a) = 0) := by
  have empty : Admissible (0 : Vec (Aux G B D L)) := by
    constructor <;> simp [Bit,selectBit,payload]
  have r : combined e f (x,y,t,z,a) = 0 ↔ switch (t,z,a) = 0 ∧ guardAux a = 0 ∧
      check e (marks x y - decode f a) z = 0 := by
    change (_,_,_) = ((0,0,0) : Reply G B D L H) ↔ _
    rw [Prod.mk.injEq]; exact and_congr_right fun _ => iff_of_eq (Prod.mk.injEq ..)
  rw [r,switch_eq,guard_ok,solution]
  constructor
  · rintro ⟨(⟨rfl,rfl⟩|⟨rfl,rfl⟩),ok,eq⟩
    · exact .inl ⟨rfl,rfl,by simpa [decode_zero] using eq⟩
    rw [blank_code,sub_eq_zero] at eq
    exact .inr ⟨rfl,rfl,ok,congrFun eq⟩
  rintro (⟨rfl,rfl,sol⟩|⟨rfl,rfl,ok,eq⟩)
  · exact ⟨.inl ⟨rfl,rfl⟩,empty,by simpa [decode_zero] using sol⟩
  exact ⟨.inr ⟨rfl,rfl⟩,ok,(blank_code ..).mpr (sub_eq_zero.mpr (funext eq))⟩

theorem all_sound (x y : Vec (G × B)) (z : Store G B D L H)
    (p : combined e f (x,y,z) = 0) : Valid x y := by
  rcases (combined_eq ..).mp p with ⟨_,_,a⟩|⟨_,_,b⟩
  · exact fun i => (legal ..).mp (check_sound _ a i)
  exact Routing.sound _ _ _ _ b

theorem sparse_complete [Fintype G] [Fintype B] {n : ℕ} (a : Routes f n)
    (x y : Vec (G × B)) (p : Valid x y) (sm : Routing.weight y ≤ n) :
    ∃ z, combined e f (x,y,z) = 0 := by
  obtain ⟨z,sol⟩ := a.complete _ _ p sm
  exact ⟨(1,0,z),(combined_eq ..).mpr (.inr ⟨rfl,rfl,sol⟩)⟩

end Hexagon
end Mettapedia.Combinatorics.WitnessRigidity
