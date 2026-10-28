import MettapediaFourColor.JointTriangleInputs
import MettapediaFourColor.SkeletonThirdRepair

/-!
# Two triangle operations share the intermediate field and interface

The intermediate boundary is the one produced by the first operation.
It is not reset to another presentation of the same interior skeleton.
Both descents preserve all selected edges and one common exterior relation.
Only the retained R219 repair is used; neither R151's original certificate
nor the intermediate R191 certificate enters the argument.

The final native contract is checked separately. The standard occurrence
consumer supplies the planar smaller map and strict actual dart descent.
-/

namespace FourColor.JointTriangleRepair

open Color JointTriangleInputs BoundaryTriangleContractRepair
open Mettapedia.GraphTheory.FourColor.BoundaryTriangleSubdivision

set_option maxRecDepth 32768

local instance {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (a b c : V) : DecidableRel (subdivide G a b c).Adj := fun x y => by
  cases x <;> cases y <;> dsimp [subdivide, removed] <;> infer_instance

def marked151 (x y : Fin 20) : Prop := (x=12 ∧ y=18) ∨ (x=18 ∧ y=12)
instance (x y) : Decidable (marked151 x y) := by unfold marked151; infer_instance

theorem marks151 : ∀ d : Fin 90,
    marked151 (vertex151 d) (vertex151 (table151.map.edge d)) ↔
      d ∈ table151.map.insertE darts151 := by decide +kernel

theorem source151 (et : List Color) :
    (cfmap selected151).map.CcRingTrace (cfcontract selected151)
      (cfring selected151).reverse et ↔
      ContractTrace graph151 marked151 boundary151.reverse et := by
  rw [contractTrace151]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces151 marked151 darts151
      marks151).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces151 marked151 darts151
      marks151 k,hk⟩

/-- The first operation uses an actual native boundary triangle. -/
theorem nativeTriangle :
    (32 : Fin 90) ∈ ring151 ∧ table151.map.edge 32 = 33 ∧
      IsCyclicChain (fun x y => y = table151.map.node x) [33, 41, 34] ∧
      [33, 41, 34].map vertex151 = [5, 16, 6] := by
  unfold IsCyclicChain
  decide +kernel

/-- Constructor-defined intermediate graph, with no independent repair axiom. -/
def middle : SimpleGraph (Fin 21) :=
  (subdivide graph151 6 5 16).comap (finSuccEquiv' (6 : Fin 21))
instance : DecidableRel middle.Adj := by unfold middle; infer_instance

def markedMiddle (x y : Fin 21) : Prop := (x=13 ∧ y=19) ∨ (x=19 ∧ y=13)
instance (x y) : Decidable (markedMiddle x y) := by unfold markedMiddle; infer_instance

def middlePorts : List (Fin 21) := [7, 6, 5, 4, 3, 2, 1, 0, 12, 11, 10, 9, 8]

def firstInsertion : (subdivide graph151 6 5 16) ≃g middle where
  toEquiv := (finSuccEquiv' (6 : Fin 21)).symm
  map_rel_iff' := by decide +kernel

theorem firstMarks : ∀ x y : Option (Fin 20),
    lifted marked151 x y ↔ markedMiddle (firstInsertion x) (firstInsertion y) := by
  decide +kernel

def firstTail : List (Fin 20) := [4, 3, 2, 1, 0, 11, 10, 9, 8, 7]

theorem firstLower : boundary151.reverse.rotate 6 = 6 :: 5 :: firstTail := by
  decide +kernel

theorem firstUpper :
    (BoundaryTriangleRepair.ports (6 : Fin 20) 5 firstTail).map firstInsertion =
      middlePorts := by decide +kernel

def secondInsertion : (subdivide middle 1 0 19) ≃g SkeletonThirdInputs.graph219 where
  toEquiv := (finSuccEquiv' (1 : Fin 22)).symm
  map_rel_iff' := by decide +kernel

theorem secondMarks : ∀ x y : Option (Fin 21),
    lifted markedMiddle x y ↔
      SkeletonThirdRepair.marked219 (secondInsertion x) (secondInsertion y) := by
  decide +kernel

def secondTail : List (Fin 21) := [12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2]

theorem secondLower : middlePorts.rotate 6 = 1 :: 0 :: secondTail := by
  decide +kernel

theorem secondUpper :
    ((BoundaryTriangleRepair.ports (1 : Fin 21) 0 secondTail).map
      secondInsertion).rotate 2 = SkeletonThirdInputs.boundary219.reverse := by
  decide +kernel

/-- The same complete field is carried through the intermediate boundary. -/
theorem middleRepair : RepairsContract middle markedMiddle middlePorts := by
  apply rotate_back _ _ _ 6
  rw [secondLower]
  apply descent middle markedMiddle 1 0 19 secondTail
    (by decide +kernel) (by decide +kernel)
  exact transport secondInsertion (lifted markedMiddle) SkeletonThirdRepair.marked219
    secondMarks _ _ 2 secondUpper SkeletonThirdRepair.repair219

theorem repair151 : RepairsContract graph151 marked151 boundary151.reverse := by
  apply rotate_back _ _ _ 6
  rw [firstLower]
  apply descent graph151 marked151 6 5 16 firstTail
    (by decide +kernel) (by decide +kernel)
  apply transport firstInsertion (lifted marked151) markedMiddle firstMarks _ _ 0
  · simpa only [List.rotate_zero] using firstUpper
  · exact middleRepair

theorem reducible151 : CfReducible selected151 := by
  refine ⟨valid151,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair151 et ((source151 et).mp ht) outside closed start
  exact ⟨es,(ringTrace151 es).mpr hs,ho⟩

end FourColor.JointTriangleRepair
