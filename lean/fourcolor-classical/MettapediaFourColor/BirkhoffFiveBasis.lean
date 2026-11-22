import MettapediaFourColor.BirkhoffJointBoundary

/-!
# The six existing Birkhoff cap programs on a five-vertex boundary

The basis is the one in Gonthier and Emery's `birkhoffCheck_four_one`:
five paired-port caps and one cone cap. The boundary interpretation keeps
the complete five-colour word in either orientation. This finite interface
calculation does not assume colourability of any surrounding graph.
-/
namespace FourColor.BirkhoffFiveBasis

open Color

def basis : Fin 6 → CProg := ![
  [.U,.Y],[.R 1,.U,.Y],[.R 2,.U,.Y],[.R 3,.U,.Y],[.R 4,.U,.Y],
  [.H,.R 4,.Y,.Y,.Y]]

def checkBasis (tree : Ctree) : Bool :=
  ((List.ofFn basis).map cpcolor).any (Ctree.disjoint tree)

theorem checked : birkhoffCheck2 4 checkBasis 10
    (initTree 4) (gtreeInitTree 4) (initTree 4) (gtreeInitTree 4) = true := by
  decide +kernel

def Proper (c : Fin 5 → Color) : Prop :=
  c 0 ≠ c 1 ∧ c 1 ≠ c 2 ∧ c 2 ≠ c 3 ∧ c 3 ≠ c 4 ∧ c 4 ≠ c 0

def RootDifferent (c : Fin 5 → Color) (root : Fin 5) : Prop :=
  ∀ j, root ≠ j → c root ≠ c j

def Cone (c : Fin 5 → Color) : Prop := ∃ apex : Color, ∀ j, c j ≠ apex

instance (c : Fin 5 → Color) : Decidable (Proper c) := by unfold Proper; infer_instance
instance (c : Fin 5 → Color) (root : Fin 5) : Decidable (RootDifferent c root) := by
  unfold RootDifferent
  infer_instance
instance (c : Fin 5 → Color) : Decidable (Cone c) := by unfold Cone; infer_instance

def boundaryTrace (backward : Bool) (c : Fin 5 → Color) : List Color :=
  if backward then (trace (List.ofFn c)).reverse else trace (List.ofFn c)

def accepts (i : Fin 6) (backward : Bool) (c : Fin 5 → Color) : Bool :=
  Ctree.mem (cpcolor (basis i)) (evenize (boundaryTrace backward c).dropLast)

def pairRoot (backward : Bool) (i : Fin 5) : Fin 5 :=
  if backward then i - 1 else 4 - i

theorem pair_accept (backward : Bool) (i : Fin 5) (c : Fin 5 → Color)
    (proper : Proper c) (pair : c (pairRoot backward i) = c (pairRoot backward i + 2)) :
    accepts i.castSucc backward c = true := by
  revert c
  cases backward <;> fin_cases i <;> decide +kernel

theorem cone_accept (backward : Bool) (c : Fin 5 → Color)
    (proper : Proper c) (cone : Cone c) : accepts 5 backward c = true := by
  revert c
  cases backward <;> decide +kernel

/-- The fan root contract does not imply the first reference paired-port contract. -/
theorem fan_not_basis : ∃ c : Fin 5 → Color,
    Proper c ∧ RootDifferent c 0 ∧ accepts 0 false c = false := by
  exact ⟨![c0,c1,c2,c1,c3],by decide +kernel,by decide +kernel,by decide +kernel⟩

end FourColor.BirkhoffFiveBasis
