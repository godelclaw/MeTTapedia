import MettapediaFourColor.TwoPortCutMove
import MettapediaFourColor.NativeFivePortDarts

/-!
# Native ten-cycle ports alternate by actual cut movement

Two adjacent old cut ports could be moved to the other shore without
changing the five crossing edges. Both cycles survive in original vertices.
The resulting shore would have two fewer vertices, contradicting native
five-cut peeling, which counts every such shore as five modulo ten.
-/
namespace FourColor.NativeAlternatingPorts

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24CubicSmallBoundaryCycle GoertzelV24RotationCutDartDecomposition
open L0NativeMinimumPerimeter NativeTriangularDual

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] (rotation : Data G)
  (sphere : SphericalSixStarSupply.Sphere G rotation)
  (degrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6)

local notation "R" => rotation.toRotationSystem
local notation "H" => graph rotation sphere
local notation "D" => data rotation sphere (NativeFiveSixDual.low degrees)
local instance dualAdj : DecidableRel (H).Adj := NativeFivePortRoles.dualAdj rotation sphere

variable (cut : ExactSizedCyclicEdgeCut (graph rotation sphere) 5)
  (boundary : BoundaryCycle (data rotation sphere (NativeFiveSixDual.low degrees))
    {f | cut.side f}) (ten : boundary.walk.length = 10)
  (large : 6 ≤ Nat.card {f // cut.side f})
  (opposite : 6 ≤ Nat.card {f // ¬ cut.side f})

local notation "row" => NativeFivePortRoles.point rotation sphere degrees cut boundary ten
local notation "mask" => NativeFivePortRoles.mask rotation sphere degrees cut boundary ten

theorem port_edge (p : BoundaryDart (D).toRotationSystem cut.side) :
    ∃ e ∈ cut.edgeCut, p.val.val.fst ∈ e.val := by
  let e : (H).edgeSet := ⟨p.val.val.edge,p.val.val.edge_mem⟩
  refine ⟨e,(cut.hcut_eq e).mpr ?_,Sym2.mem_mk_left _ _⟩
  exact ⟨p.val.val.fst,p.val.val.snd,Sym2.mem_mk_left _ _,Sym2.mem_mk_right _ _,
    p.val.property,p.property⟩

include large opposite in
theorem nonadjacent (i j : Fin 10)
    (adjacent : (H).Adj (row i) (row j))
    (first : (mask).val.testBit i.val = true)
    (second : (mask).val.testBit j.val = true) : False := by
  obtain ⟨p,pAt⟩ := (NativeFivePortRoles.bit_iff rotation sphere degrees
    cut boundary ten i).mp first
  obtain ⟨q,qAt⟩ := (NativeFivePortRoles.bit_iff rotation sphere degrees
    cut boundary ten j).mp second
  let removed := TwoPortCutMove.removedSide cut.side (row i) (row j)
  have firstInside := NativeFivePortDarts.row_kept rotation sphere degrees cut boundary ten i
  have secondInside := NativeFivePortDarts.row_kept rotation sphere degrees cut boundary ten j
  have inside : HasCycleOnSide H removed := by
    apply (NativeFiveCutLength.interior_cycle_of_unique rotation sphere degrees cut
      (ExactFivePeeling.port_unique rotation sphere degrees cut) boundary large).mono
    intro x inner
    refine ⟨⟨inner.choose,?_⟩,?_⟩
    · intro same
      apply NativeFivePortDarts.row_not_inside rotation sphere degrees cut boundary ten i
      simpa only [same] using inner
    · intro same
      apply NativeFivePortDarts.row_not_inside rotation sphere degrees cut boundary ten j
      simpa only [same] using inner
  have outside : HasCycleOnSide H (fun x => ¬ removed x) :=
    cut.houtside_cycle.mono (fun _ notOld moved => notOld moved.1.1)
  have firstPort : ∃ e ∈ cut.edgeCut, row i ∈ e.val := by
    rw [pAt]
    exact port_edge rotation sphere degrees cut p
  have secondPort : ∃ e ∈ cut.edgeCut, row j ∈ e.val := by
    rw [qAt]
    exact port_edge rotation sphere degrees cut q
  have count := TwoPortCutMove.boundary_card cut
    (ExactFivePeeling.matching rotation sphere degrees cut) adjacent firstInside secondInside
    (NativeTenCycleDarts.regular rotation sphere degrees _)
    (NativeTenCycleDarts.regular rotation sphere degrees _) firstPort secondPort
  let moved : ExactSizedCyclicEdgeCut H 5 := {
    edgeCut := crossingEdgeFinset H removed
    side := removed
    hcut_eq := mem_crossingEdgeFinset_iff removed
    hcard_eq := count
    hinside_cycle := inside
    houtside_cycle := outside }
  let inclusion : {x // ¬ cut.side x} → {x // ¬ moved.side x} :=
    fun x => ⟨x.val,fun kept => x.property kept.1.1⟩
  have injective : Function.Injective inclusion := by
    intro x y same
    exact Subtype.ext (congrArg (fun x : {x // ¬ moved.side x} => x.val) same)
  have outsideCount := Fintype.card_le_of_injective inclusion injective
  simp only [← Nat.card_eq_fintype_card] at outsideCount
  have movedOutside : 6 ≤ Nat.card {x // ¬ moved.side x} := by omega
  obtain ⟨last,n,_,_,oldCount⟩ :=
    ExactFiveTerminalPeeling.reaches_five rotation sphere degrees cut opposite
  obtain ⟨last',m,_,_,newCount⟩ :=
    ExactFiveTerminalPeeling.reaches_five rotation sphere degrees moved movedOutside
  have changeCount := TwoPortCutMove.removed_card cut.side adjacent.ne firstInside secondInside
  change Nat.card {x // moved.side x}+2 = Nat.card {x // cut.side x} at changeCount
  omega

include large opposite in
theorem separated (i : Fin 10) (first : (mask).val.testBit i.val = true) :
    (mask).val.testBit (i+1).val = false := by
  cases second : (mask).val.testBit (i+1).val
  · rfl
  · exact (nonadjacent rotation sphere degrees cut boundary ten large opposite i (i+1)
      (NativeTenCycleRecognition.adjacent rotation sphere degrees cut boundary ten i)
      first second).elim

private theorem masks : ∀ m : Fin 1024,
    FivePortLayerCode.count m.val = 5 →
    (∀ i : Fin 10, m.val.testBit i.val = true → m.val.testBit (i+1).val = false) →
    m.val = 341 ∨ m.val = 682 := by decide +kernel

include large opposite in
theorem alternating : (mask).val = 341 ∨ (mask).val = 682 :=
  masks mask (NativeFivePortRoles.five rotation sphere degrees cut boundary ten)
    (separated rotation sphere degrees cut boundary ten large opposite)

end
end FourColor.NativeAlternatingPorts
