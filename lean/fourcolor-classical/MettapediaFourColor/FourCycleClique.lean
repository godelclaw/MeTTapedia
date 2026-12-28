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
theorem induced_degree_le [Finite V] (G : SimpleGraph V) (s : Finset V) :
    ∀ v, ((G.induce (s : Set V)).neighborSet v).ncard ≤ (G.neighborSet v.val).ncard := by
  let _ := Fintype.ofFinite V
  intro v
  rw [← Set.fintypeCard_eq_ncard, ← Set.fintypeCard_eq_ncard]
  exact Fintype.card_le_of_injective
    (fun w : (G.induce (s : Set V)).neighborSet v =>
      (⟨w.val.val,w.property⟩ : G.neighborSet v.val))
    (fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun w : G.neighborSet v.val => w.val) h)))

omit [Fintype V] [DecidableEq V] in
theorem induced_below [Finite V] (G : SimpleGraph V) (s : Finset V) :
    Below G (G.induce (s : Set V)) :=
  ⟨⟨Subtype.val,Subtype.val_injective⟩,induced_degree_le G s⟩

theorem induced_tracks {s t : Finset V} (cover : s ∪ t = Finset.univ)
    (small : (s ∩ t).card ≤ 3)
    (edges : ∀ ⦃u v⦄, u ∈ s → u ∉ t → v ∈ t → v ∉ s → ¬G.Adj u v) :
    Tracks G (G.induce (s : Set V)) ⟨Subtype.val,Subtype.val_injective⟩ := by
  refine Fringe.tracks (fringe_shore cover (small.trans (by decide)) edges ?_) (fun _ _ h => h)
  exact fun v => ⟨fun m => ⟨⟨v,m⟩,rfl⟩,by rintro ⟨u,rfl⟩; exact u.property⟩

theorem clique {left right : Finset V} (c : NativeCut G rotation left right)
    (ih : StarSmaller G) : G.Colorable 4 := by
  obtain ⟨a⟩ := ih _ _ c.sphereLeft (by simpa only [Nat.card_eq_fintype_card] using c.strictLeft)
    ⟨Subtype.val,Subtype.val_injective⟩ (induced_degree_le G left) (fun _ _ _ _ h => h)
    (induced_tracks c.split.cover c.split.small c.split.edges)
  obtain ⟨b⟩ := ih _ _ c.sphereRight (by simpa only [Nat.card_eq_fintype_card] using c.strictRight)
    ⟨Subtype.val,Subtype.val_injective⟩ (induced_degree_le G right) (fun _ _ _ _ h => h)
    (induced_tracks (t := left) (by rw [Finset.union_comm]; exact c.split.cover)
      (by rw [Finset.inter_comm]; exact c.split.small)
      (fun ⦃_ _⦄ hu nu hv nv e => c.split.edges hv nv hu nu e.symm))
  obtain ⟨_,field,_,_⟩ := reconstruct G rotation c a b
  exact ⟨field⟩

include sphere in
theorem no_cut (ih : StarSmaller G) (no : ¬ G.Colorable 4) : IsAtom G Finset.univ := by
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
