import MettapediaFourColor.FourCycleDescent
import MettapediaFourColor.SimplicialSphericalPruning
import MettapediaFourColor.NativeThreeNeighbours
import MettapediaFourColor.NativeTriangleInteriorCurvature

/-!
# A small clique separator preserves every degree bound
-/
namespace FourColor.FourCycleDescent

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open IntrinsicSphericalAssembly IntrinsicCliqueAtoms

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (rotation : Data G) (sphere : SphericalSixStarSupply.Sphere G rotation)

local notation "R" => rotation.toRotationSystem

omit [Fintype V] [DecidableEq V] in
theorem induced_below [Finite V] (G : SimpleGraph V) (s : Finset V) :
    Below G (G.induce (s : Set V)) := by
  let _ := Fintype.ofFinite V
  refine ⟨⟨Subtype.val,Subtype.val_injective⟩,fun v => ?_⟩
  rw [← Set.fintypeCard_eq_ncard, ← Set.fintypeCard_eq_ncard]
  exact Fintype.card_le_of_injective
    (fun w : (G.induce (s : Set V)).neighborSet v =>
      (⟨w.val.val,w.property⟩ : G.neighborSet v.val))
    (fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun w : G.neighborSet v.val => w.val) h)))

theorem clique {left right : Finset V} (c : NativeCut G rotation left right)
    (ih : Smaller G) : G.Colorable 4 := by
  obtain ⟨a⟩ := ih _ _ c.sphereLeft (by simpa only [Nat.card_eq_fintype_card] using c.strictLeft)
    (induced_below G left)
  obtain ⟨b⟩ := ih _ _ c.sphereRight (by simpa only [Nat.card_eq_fintype_card] using c.strictRight)
    (induced_below G right)
  obtain ⟨_,field,_,_⟩ := reconstruct G rotation c a b
  exact ⟨field⟩

include sphere in
theorem no_cut (ih : Smaller G) (no : ¬ G.Colorable 4) : IsAtom G Finset.univ := by
  rintro ⟨left,right,split⟩
  exact no (clique rotation (cut_of_split G rotation sphere split) ih)

include sphere in
theorem no_three (large : 4 < Fintype.card V) (atom : IsAtom G Finset.univ)
    (v : V) (eq : G.degree v = 3) : False := by
  have eq' : EulerianSphere.degree (R) v = 3 :=
    (EulerianSimpleColouring.degree G rotation v).trans eq
  have sim : SimplicialSphericalPruning.Simplicial G v := by
    refine ⟨G.neighborFinset v,?_,by rw [card_neighborFinset_eq_degree,eq],
      fun w e => (G.mem_neighborFinset _ _).mpr e⟩
    intro a ha b hb ne
    have adj := NativeThreeNeighbours.adjacent (R) (EulerianSphere.ofSimple rotation sphere)
      (u := a) (w := b) eq'
    rw [EulerianSimpleColouring.primal] at adj
    exact adj ((G.mem_neighborFinset _ _).mp ha) ((G.mem_neighborFinset _ _).mp hb) ne
  obtain ⟨right,split⟩ := SimplicialSphericalPruning.split_vertex G v large sim
  exact atom ⟨_,right,split⟩

end
end FourColor.FourCycleDescent
