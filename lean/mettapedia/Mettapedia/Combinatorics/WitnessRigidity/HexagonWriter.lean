import Mettapedia.Combinatorics.WitnessRigidity.HexagonProjection
import Mettapedia.Combinatorics.WitnessRigidity.HexagonPatch

/-!
# Simultaneous fixed increments and shared direction
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Hexagon

open Lift

open Routing
variable {G B D L H : Type*} [Fintype D] [DecidableEq D]
  (e : G × B ≃ H × Cell) (f : G → D → L) [DecidableEq G] [DecidableEq B] [DecidableEq H]

def primary (G B D L : Type*) (z : Pack H) : Store G B D L H := (0,z,0)

def writer (i : G × B) (a b : F) : Store G B D L H :=
  primary G B D L (unitCode e i (mark a b))

omit [DecidableEq G] [DecidableEq B] [DecidableEq H] in
theorem main_mode (x y : Vec (G × B)) (z : Pack H) (sol : check e (marks x y) z = 0) :
    combined e f (x,y,primary G B D L z) = 0 :=
  (combined_eq ..).mpr (.inl ⟨rfl,rfl,sol⟩)

omit [DecidableEq G] [DecidableEq B] [DecidableEq H] in
theorem baseline (x : Vec (G × B)) : combined e f (x,0,0) = 0 := by
  apply main_mode e f _ _ 0
  rw [show marks x 0 = 0 from funext fun _ => mark_zero _]
  exact check_zero _

theorem written (i : G × B) (x y : Vec (G × B)) (a b : F)
    (legalMark : Bit (mark a b)) (only : marks x y = Pi.single i (mark a b)) :
    combined e f (x,y,writer (D := D) (L := L) e i a b) = 0 := by
  apply main_mode
  rw [only]
  exact one _ legalMark _

theorem single (i : G × B) (a b : F) (ok : a = 0 → b = 0) :
    combined e f (Pi.single i a,Pi.single i b,writer e i a b) = 0 := by
  apply written _ _ _ _ _ _ _ ((legal ..).mpr ok)
  ext j
  by_cases ne : j = i <;> simp [marks,ne,mark_zero]

theorem increments (x : Vec (G × B)) (i : G × B) (ne : x i ≠ 0) :
    combined e f (x,Pi.single i 1,if x i = 1 then writer e i 1 1 else 0) = 0 := by
  have p := (legal (x i) 1).mpr (fun u => False.elim (ne u))
  have sol := written e f i x (Pi.single i 1) (x i) 1 p (by
    ext j
    by_cases eq : j = i <;> simp [eq,marks,mark_zero])
  split
  next eq => rwa [eq] at sol
  next eq =>
    have zero := p.resolve_right (mt (mark_one _).mp eq)
    simpa [writer,primary,unitCode,zero,Prod.mk_zero_zero] using sol

end Hexagon
end Mettapedia.Combinatorics.WitnessRigidity
