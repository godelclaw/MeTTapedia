import MettapediaFourColor.TwoTipPinchedDisk
import MettapediaFourColor.GraphTraceSymmetry
import MettapediaFourColor.FourCycleShoreReconstruction

/-!
# The physical attachment obstruction has a genuine four-cycle continuation

Geometry supplies both diagonal caps and the Kempe-closed actual shores.
Strict native induction colours each admitted cap. The complete witnesses
are coordinated across all four shared vertices and reconstruct the
original sphere. Only the existing smaller-map induction hypothesis remains;
no independent boundary colouring or successful repair is assumed.
This is the displayed physical sphere, not universal two-tip supply.
-/
namespace FourColor.TwoTipPinchedContinuation

open SimpleGraph Mettapedia.GraphTheory.FourColor
open KempeBoundarySplit FourCycleJointColouring

noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

abbrev source := TwoTipPinchedControl.graph
abbrev leftGraph := source.induce (TwoTipPinchedControl.left : Set TwoTipPinchedControl.V)
abbrev rightGraph := source.induce (TwoTipPinchedControl.right : Set TwoTipPinchedControl.V)

def halfTurn (v : TwoTipPinchedControl.V) : TwoTipPinchedControl.V :=
  ![0,6,7,8,9,10,1,2,3,4,5,11,13,12,19,20,21,22,23,14,15,16,17,18] v

theorem involutive : Function.Involutive halfTurn := by
  unfold Function.Involutive
  decide +kernel
theorem adjacency : ∀ u v, source.Adj (halfTurn u) (halfTurn v) ↔ source.Adj u v :=
  by decide +kernel
theorem to_right : ∀ v : TwoTipPinchedCaps.W,
    halfTurn v.val ∈ TwoTipPinchedControl.right := by decide +kernel
theorem to_left : ∀ v : ↥TwoTipPinchedControl.right,
    halfTurn v.val ∈ TwoTipPinchedControl.left := by decide +kernel

def shores : leftGraph ≃g rightGraph where
  toEquiv := {
    toFun := fun v => ⟨halfTurn v.val,to_right v⟩
    invFun := fun v => ⟨halfTurn v.val,to_left v⟩
    left_inv := fun v => Subtype.ext (involutive v.val)
    right_inv := fun v => Subtype.ext (involutive v.val) }
  map_rel_iff' := by intro u v; exact adjacency u.val v.val

def ports (i : Fin 4) : TwoTipPinchedControl.V := (TwoTipPinchedDisk.ports i).val
theorem on_left : ∀ i, ports i ∈ TwoTipPinchedControl.left := by decide +kernel
theorem on_right : ∀ i, ports i ∈ TwoTipPinchedControl.right := by decide +kernel
def rightPorts (i : Fin 4) : ↥TwoTipPinchedControl.right := ⟨ports i,on_right i⟩

theorem ordered : ((List.ofFn TwoTipPinchedDisk.ports).map shores).reverse.rotate 3 =
    List.ofFn rightPorts := by decide +kernel

theorem inverse_ports : ∀ i : Fin 4, shores.symm (rightPorts i) = TwoTipPinchedDisk.ports (-i) :=
  by decide +kernel

theorem right_closed : KempeClosed (GraphTrace rightGraph (List.ofFn rightPorts)) := by
  have moved := GraphTraceSymmetry.iso_closed shores (List.ofFn TwoTipPinchedDisk.ports)
    TwoTipPinchedDisk.actual_closed
  have reversed := GraphTraceSymmetry.reverse_closed rightGraph _ moved
  have recentred := GraphTraceSymmetry.rotate_closed rightGraph _ 3 reversed
  rwa [ordered] at recentred

def palette : Fin 4 ≃ Color :=
  (Fintype.equivFinOfCardEq (by decide : Fintype.card Color = 4)).symm

variable (smaller : NativeTwoSeamContinuation.Smaller
  TwoTipPinchedControl.rotation.toRotationSystem)

def capColour (b : Bool) : (TwoTipPinchedCaps.graph b).Coloring Color :=
  (TwoTipPinchedCaps.graph b).recolorOfEmbedding palette.toEmbedding
    (TwoTipPinchedCaps.colourable smaller b).some

def leftColour (b : Bool) : leftGraph.Coloring Color :=
  .mk (capColour smaller b) (fun edge =>
    (capColour smaller b).valid (TwoTipPinchedCaps.shore_edges b _ _ edge))

def rightColour (b : Bool) : rightGraph.Coloring Color :=
  .mk (fun v => leftColour smaller b (shores.symm v))
    (fun edge => (leftColour smaller b).valid (shores.symm.map_rel_iff.mpr edge))

theorem left_diagonal02 : leftColour smaller false (TwoTipPinchedDisk.ports 0) ≠
    leftColour smaller false (TwoTipPinchedDisk.ports 2) :=
  (capColour smaller false).valid TwoTipPinchedCaps.first_diagonal

theorem left_diagonal13 : leftColour smaller true (TwoTipPinchedDisk.ports 1) ≠
    leftColour smaller true (TwoTipPinchedDisk.ports 3) :=
  (capColour smaller true).valid TwoTipPinchedCaps.second_diagonal

theorem right_diagonal02 : rightColour smaller false (rightPorts 0) ≠
    rightColour smaller false (rightPorts 2) := by
  change leftColour smaller false (shores.symm (rightPorts 0)) ≠
    leftColour smaller false (shores.symm (rightPorts 2))
  rw [inverse_ports,inverse_ports]
  exact left_diagonal02 smaller

theorem right_diagonal13 : rightColour smaller true (rightPorts 1) ≠
    rightColour smaller true (rightPorts 3) := by
  change leftColour smaller true (shores.symm (rightPorts 1)) ≠
    leftColour smaller true (shores.symm (rightPorts 3))
  rw [inverse_ports,inverse_ports]
  exact (left_diagonal13 smaller).symm

include smaller in
theorem reconstruct : Nonempty (source.Coloring Color) := by
  obtain ⟨cover,_shared,_leftCard,_rightCard,edges⟩ := TwoTipPinchedControl.shore_partition
  have shared : ∀ v, v ∈ TwoTipPinchedControl.left → v ∈ TwoTipPinchedControl.right →
      ∃ i, ports i = v := by decide +kernel
  have cycle : BoundaryCycle source ports := by unfold BoundaryCycle; decide +kernel
  obtain ⟨_a,_b,whole,_atLeft,_atRight⟩ := FourCycleShoreReconstruction.reconstruct source
    Finset.univ TwoTipPinchedControl.left TwoTipPinchedControl.right
    (Finset.subset_univ _) (Finset.subset_univ _) cover edges ports on_left on_right shared
    TwoTipPinchedDisk.actual_closed right_closed cycle
    (leftColour smaller false) (leftColour smaller true)
    (rightColour smaller false) (rightColour smaller true)
    (left_diagonal02 smaller) (left_diagonal13 smaller)
    (right_diagonal02 smaller) (right_diagonal13 smaller)
  exact ⟨.mk (fun v => whole ⟨v,Finset.mem_univ _⟩) (fun edge => whole.valid edge)⟩

include smaller in
theorem colourable : source.Colorable 4 := by
  obtain ⟨whole⟩ := reconstruct smaller
  exact ⟨source.recolorOfEmbedding palette.symm.toEmbedding whole⟩

end
end FourColor.TwoTipPinchedContinuation
