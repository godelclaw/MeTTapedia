import MettapediaFourColor.NativeQuadrilateralGraph

/-!
# Actual cone spokes supply both ordered quadrilateral diagonals

A spoke based at port i fills the diagonal between its two neighbours
on the induced four-cycle. The endpoints may be exchanged by orientation;
the complete graph witness and its boundary inequalities are preserved.
The boundary ports and their adjacency are geometric inputs, not successful
colouring choices.
-/
namespace FourColor.QuadrilateralDiagonalPorts

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness GoertzelV24FaceOrbitIncidence
open TriangularDiskDouble EulerianSphere NativeQuadrilateralFilling

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (disk : DiskGeometry R) (simple : NativeSimpleCore.Simple R)
  (four : (orbitFaceDarts R (outer R)).card = 4)
  (ports : Fin 4 ↪ V)
  (boundaryPorts : ∀ v, boundary R v ↔ ∃ i, ports i = v)
  (edges : ∀ i j, (rotationPrimalGraph R).Adj (ports i) (ports j) ↔ (cycleGraph 4).Adj i j)

local instance : Fintype (NativeDiskCone.Vertex R) :=
  FinsetCoe.fintype (NativeDiskCone.vertices R)

def outerDart (i : Fin 4) : OuterDart R :=
  ⟨((boundaryPorts _).mpr ⟨i,rfl⟩).choose,
    ((boundaryPorts _).mpr ⟨i,rfl⟩).choose_spec.1⟩

theorem outer_at (i : Fin 4) : R.vertOf (outerDart R ports boundaryPorts i).val = ports i :=
  ((boundaryPorts _).mpr ⟨i,rfl⟩).choose_spec.2

local notation "o" => outerDart R ports boundaryPorts
local notation "S" => cone R disk simple four
local notation "g" => cone_geometry R disk simple four
local notation "e" => NativeQuadrilateralGraph.endpoint R disk simple four

theorem corner_edge (i : Fin 4) (j : Fin 6) :
    (NativeDiskCone.graph R).Adj
      (TriangularFlip.corner (S) (spoke R (o i)) (TriangularFlip.sourceIndex j))
      (TriangularFlip.corner (S) (spoke R (o i)) (TriangularFlip.targetIndex j)) := by
  have nativeEdge : (rotationPrimalGraph (S)).Adj
      (TriangularFlip.corner (S) (spoke R (o i)) (TriangularFlip.sourceIndex j))
      (TriangularFlip.corner (S) (spoke R (o i)) (TriangularFlip.targetIndex j)) :=
    ⟨TriangularFlip.chart (S) (spoke R (o i)) j,
      TriangularFlip.chart_source (S) (spoke R (o i)) j,
      TriangularFlip.chart_target (S) (spoke R (o i)) g j⟩
  simpa only [EulerianSimpleColouring.primal] using nativeEdge

theorem endpoint_one (i : Fin 4) : e (o i) 1 = ports i := by
  apply NativeDiskCone.old_injective R
  rw [NativeQuadrilateralGraph.endpoint_value R disk simple four (o i) 1 (by decide)]
  change NativeDiskCone.old R (R.vertOf (o i).val) = NativeDiskCone.old R (ports i)
  rw [outer_at]

theorem endpoint_boundary (i : Fin 4) : boundary R (e (o i) 2) ∧ boundary R (e (o i) 3) := by
  constructor
  · apply (NativeDiskCone.apex_adj R _).mp
    rw [NativeQuadrilateralGraph.endpoint_value R disk simple four (o i) 2 (by decide)]
    exact (corner_edge R disk simple four ports boundaryPorts i 2).symm
  · apply (NativeDiskCone.apex_adj R _).mp
    rw [NativeQuadrilateralGraph.endpoint_value R disk simple four (o i) 3 (by decide)]
    exact corner_edge R disk simple four ports boundaryPorts i 4

theorem endpoint_adjacent (i : Fin 4) :
    (rotationPrimalGraph R).Adj (ports i) (e (o i) 2) ∧
      (rotationPrimalGraph R).Adj (ports i) (e (o i) 3) := by
  rw [← endpoint_one R disk simple four ports boundaryPorts i]
  constructor
  · apply (NativeDiskCone.old_adj R _ _).mp
    rw [NativeQuadrilateralGraph.endpoint_value R disk simple four (o i) 1 (by decide),
      NativeQuadrilateralGraph.endpoint_value R disk simple four (o i) 2 (by decide)]
    exact corner_edge R disk simple four ports boundaryPorts i 1
  · apply (NativeDiskCone.old_adj R _ _).mp
    rw [NativeQuadrilateralGraph.endpoint_value R disk simple four (o i) 1 (by decide),
      NativeQuadrilateralGraph.endpoint_value R disk simple four (o i) 3 (by decide)]
    exact (corner_edge R disk simple four ports boundaryPorts i 5).symm

private theorem neighbour_pair : ∀ i a b : Fin 4,
    (cycleGraph 4).Adj i a → (cycleGraph 4).Adj i b → a ≠ b →
      (a = i-1 ∧ b = i+1) ∨ (a = i+1 ∧ b = i-1) := by decide +kernel

include boundaryPorts edges in
theorem endpoints (i : Fin 4) :
    (e (o i) 2 = ports (i-1) ∧ e (o i) 3 = ports (i+1)) ∨
      (e (o i) 2 = ports (i+1) ∧ e (o i) 3 = ports (i-1)) := by
  obtain ⟨a,atA⟩ := (boundaryPorts _).mp
    (endpoint_boundary R disk simple four ports boundaryPorts i).1
  obtain ⟨b,atB⟩ := (boundaryPorts _).mp
    (endpoint_boundary R disk simple four ports boundaryPorts i).2
  have adjacent := endpoint_adjacent R disk simple four ports boundaryPorts i
  have first : (cycleGraph 4).Adj i a := (edges i a).mp (atA.symm ▸ adjacent.1)
  have second : (cycleGraph 4).Adj i b := (edges i b).mp (atB.symm ▸ adjacent.2)
  have different : a ≠ b := by
    intro same
    exact NativeQuadrilateralGraph.endpoints_distinct R disk simple four (o i)
      (atA.symm.trans (same ▸ atB))
  rcases neighbour_pair i a b first second different with ⟨left,right⟩ | ⟨right,left⟩
  · exact Or.inl ⟨atA.symm.trans (congrArg ports left),atB.symm.trans (congrArg ports right)⟩
  · exact Or.inr ⟨atA.symm.trans (congrArg ports right),atB.symm.trans (congrArg ports left)⟩

abbrev filling (i : Fin 4) := map R disk simple four (o i)

def colour {Palette : Type*} (i : Fin 4)
    (C : (rotationPrimalGraph
      (filling R disk simple four ports boundaryPorts i)).Coloring Palette) :
    (rotationPrimalGraph R).Coloring Palette :=
  .mk (fun v => C ((NativeQuadrilateralGraph.iso R disk simple four (o i)).symm v))
    (fun edge => C.valid
      ((NativeQuadrilateralGraph.iso R disk simple four (o i)).symm.map_rel_iff.mpr (Or.inl edge)))

include boundaryPorts edges in
theorem different {Palette : Type*} (i : Fin 4)
    (C : (rotationPrimalGraph
      (filling R disk simple four ports boundaryPorts i)).Coloring Palette) :
    colour R disk simple four ports boundaryPorts i C (ports (i-1)) ≠
      colour R disk simple four ports boundaryPorts i C (ports (i+1)) := by
  apply C.valid
  apply (NativeQuadrilateralGraph.iso R disk simple four (o i)).symm.map_rel_iff.mpr
  have diagonal := NativeQuadrilateralGraph.diagonal R disk simple four (o i)
  rcases endpoints R disk simple four ports boundaryPorts edges i with
    ⟨left,right⟩ | ⟨right,left⟩
  · rwa [left,right] at diagonal
  · exact (by rwa [right,left] at diagonal :
      (NativeQuadrilateralGraph.graph R disk simple four (o i)).Adj
        (ports (i+1)) (ports (i-1))).symm

end
end FourColor.QuadrilateralDiagonalPorts
