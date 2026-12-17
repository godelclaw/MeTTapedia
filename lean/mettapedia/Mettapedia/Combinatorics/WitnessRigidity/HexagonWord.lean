import Mettapedia.Combinatorics.WitnessRigidity.RoutingRates

/-!
# Six binary marks with a shared correction

Store their class modulo (1,1,-1,-1,-1,1). Four scalar identities
survive changing the representative and determine which classes
are allowed. A single bit selects the second family of classes.
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Hexagon

open Lift

open Routing

abbrev Cell := Bool × Fin 3
abbrev Word := Vec Cell
abbrev tip : Cell := (true,2)
abbrev Disk := {i : Cell // i ≠ tip}

def side (i : Fin 3) : F := if i = 2 then -1 else 1

def axis (i : Cell) : F := if i.1 then -side i.2 else side i.2

def total (v : Word) (b : Bool) : F := v (b,0) + v (b,1) + v (b,2)

def project (v : Word) (i : Disk) : F := v i - axis i * v tip

def expand (w : Vec Disk) (i : Cell) : F := if h : i ≠ tip then w ⟨i,h⟩ else 0

def row (v m : Word) (h : F) (i : Cell) : F :=
  v i ^ 2 - m i + side i.2 * (h - total v (!i.1)) * v i

def center (v : Word) (h : F) : F :=
  total v false * total v true + h * (total v false + total v true)

def uniform (v m : Word) (h : F) : Prop :=
  (∀ i : Cell, row v m h i = row v m h (i.1,0)) ∧
  row v m h (false,0) + row v m h (true,0) + center v h = 0

def Accepts (h : F) (m : Word) := uniform m m h

@[simp] theorem axis_tip : axis tip = 1 := by decide

theorem project_add (m n : Word) : project (m+n) = project m + project n := by
  ext i
  simp [project]
  ring

@[simp] theorem project_zero : project 0 = 0 := by ext; simp [project]

theorem representative (m : Word) : expand (project m) = m + (-m tip) • axis := by
  funext i
  simp only [expand,project,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  split
  · ring
  next e => rw [not_not.mp e,axis_tip]; ring

end Hexagon
end Mettapedia.Combinatorics.WitnessRigidity
