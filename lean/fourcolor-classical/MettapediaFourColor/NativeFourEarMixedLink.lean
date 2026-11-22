import MettapediaFourColor.PairedCycleHoles
import MettapediaFourColor.NativeFourEarTips
import MettapediaFourColor.NativeEarPairCyclicReading

/-!
# The actual four-ear child supplies two even paths between its tips

Each surviving connector is the endpoint of one actual deleted ear.
The disjoint pairs become neighbouring vertices in the child's chordless
rotation. They cover the rim except for its two actual unmatched tips.
The uniform cycle argument therefore supplies even paths, including the
case of adjacent tips and one empty path. No selected outer attachments
or compatible quotient colouring is assumed.
-/
namespace FourColor.NativeFourEarMixedLink

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness EulerianSphere NativeThreeFringeSupply
open NativeJointEarSupply NativeTightEarInterface NativeFiveEarFanGeometry
open Fin.NatCast Fin.CommRing

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (core : V) (geometry : Geometry R)
  (remaining : NativeSimpleSaturatedFrontier.Residual R core)
  (F : NativeEarBatch.Form R (threes R core))
  (rotation : Data (rotationPrimalGraph F.map))
  (d : (rotationPrimalGraph F.map).Dart)
  (cyclic : rotation.IsVertexwiseCyclic)
  (arity : (rotationPrimalGraph F.map).degree d.fst = 10)
  (atCore : d.fst = marker R core F)

def index (x : Connector R core) : Fin 10 :=
  (WheelNeighborhood.covers rotation d cyclic arity (by
    rw [atCore]
    exact lifted_adjacent R core geometry remaining F x)).choose

theorem index_value (x : Connector R core) :
    WheelNeighborhood.neighbor rotation d (index R core geometry remaining F
      rotation d cyclic arity atCore x) = lifted R core geometry remaining F x :=
  (WheelNeighborhood.covers rotation d cyclic arity (by
    rw [atCore]
    exact lifted_adjacent R core geometry remaining F x)).choose_spec

theorem index_injective : Function.Injective
    (index R core geometry remaining F rotation d cyclic arity atCore) := by
  intro x y same
  apply lifted_injective R core geometry remaining F
  rw [← index_value R core geometry remaining F rotation d cyclic arity atCore x,
    ← index_value R core geometry remaining F rotation d cyclic arity atCore y,same]

variable (chordless : ∀ i j : Fin 10,
  (rotationPrimalGraph F.map).Adj (WheelNeighborhood.neighbor rotation d i)
    (WheelNeighborhood.neighbor rotation d j) → j = i - 1 ∨ j = i + 1)

include chordless in
theorem paired (e : {x : R.D // x ∈ marked R core}) :
    (cycleGraph 10).Adj
      (index R core geometry remaining F rotation d cyclic arity atCore (e,false))
      (index R core geometry remaining F rotation d cyclic arity atCore (e,true)) := by
  have edge := NativeEarPairCyclicReading.lifted_pair R core geometry remaining F e
  rw [← index_value R core geometry remaining F rotation d cyclic arity atCore (e,false),
    ← index_value R core geometry remaining F rotation d cyclic arity atCore (e,true)] at edge
  rcases chordless _ _ edge with previous | next
  · apply cycleGraph_adj.mpr
    left
    rw [previous]
    ring
  · apply cycleGraph_adj.mpr
    right
    rw [next]
    ring

variable (a b : F.Vertex) (distinct : a ≠ b)
  (tips : NativeFourEarTips.tips R core geometry remaining F = {a,b})
  (j : Fin 10) (first : WheelNeighborhood.neighbor rotation d (0 : Fin 10) = a)
  (second : WheelNeighborhood.neighbor rotation d j = b)

include tips first second in
theorem covers (i : Fin 10) :
    (∃ x, index R core geometry remaining F rotation d cyclic arity atCore x = i) ↔
      i ≠ 0 ∧ i ≠ j := by
  let point := WheelNeighborhood.neighbor rotation d i
  have near : (rotationPrimalGraph F.map).Adj (marker R core F) point := by
    rw [← atCore]
    exact WheelNeighborhood.adjacent rotation d i
  have inj := WheelNeighborhood.neighbor_injective rotation d cyclic arity (by omega)
  have notTips : point ≠ a ∧ point ≠ b ↔ i ≠ 0 ∧ i ≠ j := by
    rw [← first,← second]
    exact ⟨fun h => ⟨fun same => h.1 (congrArg
        (WheelNeighborhood.neighbor rotation d : Fin 10 → F.Vertex) same),
      fun same => h.2 (congrArg
        (WheelNeighborhood.neighbor rotation d : Fin 10 → F.Vertex) same)⟩,
      fun h => ⟨fun same => h.1 (inj same),fun same => h.2 (inj same)⟩⟩
  constructor
  · rintro ⟨x,equal⟩
    have member : point ∈ NativeFourEarTips.active R core geometry remaining F := by
      exact Finset.mem_image.mpr ⟨x,Finset.mem_univ _,
        (index_value R core geometry remaining F rotation d cyclic arity atCore x).symm.trans
          (congrArg _ equal)⟩
    have away : point ∉ NativeFourEarTips.tips R core geometry remaining F :=
      fun tip => (Finset.mem_sdiff.mp tip).2 member
    rw [tips] at away
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at away
    exact notTips.mp away
  · intro away
    have active : point ∈ NativeFourEarTips.active R core geometry remaining F := by
      by_contra absent
      have tip : point ∈ NativeFourEarTips.tips R core geometry remaining F :=
        Finset.mem_sdiff.mpr
          ⟨((rotationPrimalGraph F.map).mem_neighborFinset _ _).mpr near,absent⟩
      rw [tips] at tip
      simp only [Finset.mem_insert,Finset.mem_singleton] at tip
      exact tip.elim (notTips.mpr away).1 (notTips.mpr away).2
    obtain ⟨x,_,same⟩ := Finset.mem_image.mp active
    refine ⟨x,inj ?_⟩
    exact (index_value R core geometry remaining F rotation d cyclic arity atCore x).trans same

include cyclic arity atCore chordless distinct tips first second in
theorem even_paths : ∃ k : ℕ, k ≤ 4 ∧ j.val = 2 * k + 1 ∧
    j.val - 1 = 2 * k ∧ 10 - j.val - 1 = 2 * (4 - k) := by
  apply PairedCycleHoles.even_paths (n := 4)
    (index R core geometry remaining F rotation d cyclic arity atCore)
    (index_injective R core geometry remaining F rotation d cyclic arity atCore)
    (paired R core geometry remaining F rotation d cyclic arity atCore chordless) 0 j
    (by intro same; exact distinct (first.symm.trans ((congrArg _ same).trans second)))
    (covers R core geometry remaining F rotation d cyclic arity atCore a b tips j first second)
    rfl

end
end FourColor.NativeFourEarMixedLink
