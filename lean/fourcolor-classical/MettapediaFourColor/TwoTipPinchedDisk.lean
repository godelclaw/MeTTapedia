import MettapediaFourColor.TwoTipPinchedCaps
import MettapediaFourColor.GraphDiskEuler

/-!
# Geometric Kempe closure for the pinched sphere's actual left shore

Deleting the cap diagonal retains exactly the original induced shore.
Its literal cyclic orders have one four-sided face and triangular inner
faces. Connectedness and the symbolic disk Euler theorem prove planarity,
and the structural Kempe theorem supplies closure of complete witnesses.
-/
namespace FourColor.TwoTipPinchedDisk

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open KempeBoundarySplit TwoTipPinchedCaps

noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
local instance : BEq W := instBEqOfDecidableEq

def star (v : W) : List W := (TwoTipPinchedCaps.star false v).filter fun w =>
  !((v.val == 0 && w.val == 11) || (v.val == 11 && w.val == 0))

theorem symmetric : ∀ u v : W, v ∈ star u → u ∈ star v := by decide +kernel
theorem loopless : ∀ v : W, v ∉ star v := by decide +kernel
theorem nodup : ∀ v : W, (star v).Nodup := by decide +kernel

abbrev graph := FiniteStarRotation.graph star symmetric loopless
instance : DecidableRel graph.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∈ star _))
instance : graph.LocallyFinite := fun v => Subtype.fintype (fun w => graph.Adj v w)

theorem graph_eq : graph = TwoTipPinchedControl.graph.induce
    (TwoTipPinchedControl.left : Set TwoTipPinchedControl.V) := by
  ext u v
  decide +kernel +revert

theorem steps : FiniteStarRotation.Steps star := by
  unfold FiniteStarRotation.Steps
  decide +kernel

def outer : graph.Dart := ⟨(⟨0,by decide⟩,⟨14,by decide⟩),by decide +kernel⟩
def rotation := FiniteStarRotation.rotation star symmetric loopless steps outer

theorem reaches : ∀ u : W, (star u).all (fun v => (star u).all (fun w =>
    decide (FiniteStarRotation.walk star u
      (((star u).idxOf w + (star u).length - (star u).idxOf v) % (star u).length) v = w))) =
    true := by decide +kernel

theorem cyclic : rotation.IsVertexwiseCyclic :=
  FiniteStarRotation.cyclic star symmetric loopless steps outer reaches

theorem descending : ∀ v : W, v ≠ ⟨0,by decide⟩ →
    nativeParent v ∈ star v ∧ rank (nativeParent v).val < rank v.val := by decide +kernel

theorem connected : graph.Connected := FiniteStarRotation.connected star symmetric loopless
  ⟨0,by decide⟩ nativeParent (fun v => rank v.val) descending

theorem darts : Fintype.card graph.Dart = 70 := by
  calc
    _ = ∑ v : W, graph.degree v := graph.dart_card_eq_sum_degrees
    _ = ∑ v : W, (star v).length := Finset.sum_congr rfl (fun v _ =>
      FiniteStarRotation.degree_eq_length star symmetric loopless nodup v)
    _ = _ := by decide +kernel

def ports : Fin 4 → W := ![⟨0,by decide⟩,⟨14,by decide⟩,⟨11,by decide⟩,⟨19,by decide⟩]

theorem boundary_edges : ∀ i : Fin 4, graph.Adj (ports i) (ports (i + 1)) := by decide +kernel
def boundaryDart (i : Fin 4) : graph.Dart := ⟨(ports i,ports (i + 1)),boundary_edges i⟩
def ring : List graph.Dart := List.ofFn boundaryDart

theorem boundary : IsCyclicChain (fun a b => b = rotation.toRotationSystem.phi a) ring := by
  change IsCyclicChain (fun a b : graph.Dart => b = rotation.vertexRotation a.symm)
    [boundaryDart 0,boundaryDart 1,boundaryDart 2,boundaryDart 3]
  rw [isCyclicChain_cons]
  decide +kernel

theorem distinct : ring.Nodup := by decide +kernel
theorem triangles : ∀ d : graph.Dart, d ∉ ring → rotation.toRotationSystem.phi
    (rotation.toRotationSystem.phi (rotation.toRotationSystem.phi d)) = d := by decide +kernel

theorem covered : Function.Surjective (fun d : graph.Dart => d.fst) := by
  have neighbours : ∀ v : W, ∃ w : W, graph.Adj v w := by decide +kernel
  intro v
  obtain ⟨w,edge⟩ := neighbours v
  exact ⟨⟨(v,w),edge⟩,rfl⟩

theorem planar : (SimpleGraphBridge.rotationHypermap rotation).Planar :=
  GraphDiskEuler.planar rotation cyclic connected covered ring (by decide +kernel)
    boundary distinct triangles (by
      simp only [Nat.card_eq_fintype_card,darts]
      decide +kernel)

theorem closed : KempeClosed (GraphTrace graph (List.ofFn ports)) := by
  have supplied := PlanarGraphBoundaryClosure.rotation_closed rotation cyclic planar
    ring boundary distinct triangles
  have ordered : ring.map (fun d => d.fst) = List.ofFn ports := by
    simp [ring,boundaryDart]
  rwa [ordered] at supplied

theorem actual_closed : KempeClosed (GraphTrace (TwoTipPinchedControl.graph.induce
    (TwoTipPinchedControl.left : Set TwoTipPinchedControl.V)) (List.ofFn ports)) :=
  graph_eq ▸ closed

end
end FourColor.TwoTipPinchedDisk
