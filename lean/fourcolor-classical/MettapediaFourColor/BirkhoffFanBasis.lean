import MettapediaFourColor.BirkhoffFiveBasis

/-!
# The five fan contracts jointly supply a pentagonal Birkhoff basis

The whole family of root-distinct boundary conditions, together with a
cone condition, is sufficient for the reference elimination procedure.
No individual fan is asserted to satisfy a paired-port contract. The
oracle quantifies over the fixed five-port interface in both orientations;
it does not enumerate surrounding maps or store a colouring table.
-/
namespace FourColor.BirkhoffFanBasis

open BirkhoffFiveBasis

def missing (tree : Ctree) (root : Fin 5) : Bool := decide
  (∀ backward : Bool, ∀ c : Fin 5 → Color, Proper c →
    RootDifferent c (if backward then -root else root) →
    Ctree.mem tree (evenize (boundaryTrace backward c).dropLast) = false)

def missingCone (tree : Ctree) : Bool := decide
  (∀ backward : Bool, ∀ c : Fin 5 → Color, Proper c → Cone c →
    Ctree.mem tree (evenize (boundaryTrace backward c).dropLast) = false)

def checkBasis (tree : Ctree) : Bool :=
  (List.ofFn fun root : Fin 5 => missing tree root).any id || missingCone tree

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
-- Kernel reduction of the fixed five-port elimination runs through ten rounds.
theorem checked : birkhoffCheck2 4 checkBasis 10
    (initTree 4) (gtreeInitTree 4) (initTree 4) (gtreeInitTree 4) = true := by
  decide +kernel

end FourColor.BirkhoffFanBasis
