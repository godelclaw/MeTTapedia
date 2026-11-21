import MettapediaFourColor.SourceRegionFaceSupply
import MettapediaFourColor.SourceFacePacking
import MettapediaFourColor.SourceJointEarAbsorption

/-!
# Actual original ear representatives supply joint boundary packing

An original representative of a native three-valent ear has exactly two
possible exterior neighbour labels. Singleton exterior fibres make this
an actual original incidence bound. Original minimum degree five supplies
a wholly internal triangle; a retained native neighbour supplies an
unselected sector. Thus the joint boundary law applies to the actual
original ears, without assuming a favourable facial occurrence.
-/
namespace FourColor.SourceEarBoundaryPacking

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24CubicSmallBoundaryCycle EulerianSphere

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {X V E : Type} [Fintype X] [DecidableEq X]
  [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {G : SimpleGraph X} [DecidableRel G.Adj]
  (rotation : Data G) (sphere : SphericalSixStarSupply.Sphere G rotation)
  (degrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6)
  (R : RotationSystem.{0, 0, 0} V E) (core : V) (selected : Finset V)
  (kept : core ∉ selected) (simple : NativeSimpleCore.Simple R)
  (three : ∀ v ∈ selected, degree R v = 3)
  (near : ∀ v ∈ selected, (rotationPrimalGraph R).Adj core v)
  (independent : ∀ u ∈ selected, ∀ v ∈ selected, ¬ (rotationPrimalGraph R).Adj u v)
  (q : X → V) (observed : G.map q = rotationPrimalGraph R)
  (single : SourceConnectedFibres.SingleCore q core)
  (label : V → X) (injective : Function.Injective label)
  (readback : ∀ v, v ≠ core → q (label v) = v)

local notation "side" => fun x : X => q x = core ∨ q x ∈ selected
local notation "faces" => SourceRegionEuler.faces rotation side
local notation "H" => rotationPrimalGraph R

include kept simple three near observed single readback in
theorem exterior_count (v : V) (member : v ∈ selected) :
    (SourceRegionFaceSupply.outsideDarts (G := G) side (label v)).card ≤ 2 := by
  have away : v ≠ core := fun same => kept (same ▸ member)
  let options := ((H).neighborFinset v).erase core
  have coreMember : core ∈ (H).neighborFinset v := by
    exact ((H).mem_neighborFinset v core).mpr (near v member).symm
  have size : options.card = 2 := by
    rw [Finset.card_erase_of_mem coreMember,SimpleGraph.card_neighborFinset_eq_degree]
    have value : (H).degree v = 3 :=
      ((H).degree_instance_independent v _ _).trans
        ((NativeSimpleRealization.degree R simple v).trans (three v member))
    omega
  let bad := SourceRegionFaceSupply.outsideDarts (G := G) side (label v)
  let encode : ↥bad → ↥options := fun d => ⟨q d.val.snd,by
    have data : d.val.fst = label v ∧ ¬ side d.val.snd := by
      simpa only [bad,SourceRegionFaceSupply.outsideDarts,Finset.mem_filter,
        Finset.mem_univ,true_and] using d.property
    obtain ⟨source,outside⟩ := data
    have off : q d.val.snd ≠ core := fun same => outside (Or.inl same)
    have different : q d.val.fst ≠ q d.val.snd := by
      intro same
      rcases single d.val.fst d.val.snd same with equal | atCore
      · exact d.val.adj.ne equal
      · exact away ((readback v away).symm.trans ((congrArg q source).symm.trans atCore))
    have edge := SimpleGraph.map_adj_apply' (f := q) d.val.adj different
    rw [observed,source,readback v away] at edge
    exact Finset.mem_erase.mpr ⟨off,((H).mem_neighborFinset v _).mpr edge⟩⟩
  have oneToOne : Function.Injective encode := by
    intro a b same
    have equal := congrArg (fun w : ↥options => w.val) same
    have first : a.val.fst = label v ∧ ¬ side a.val.snd := by
      simpa only [bad,SourceRegionFaceSupply.outsideDarts,Finset.mem_filter,
        Finset.mem_univ,true_and] using a.property
    have second : b.val.fst = label v ∧ ¬ side b.val.snd := by
      simpa only [bad,SourceRegionFaceSupply.outsideDarts,Finset.mem_filter,
        Finset.mem_univ,true_and] using b.property
    have targets : a.val.snd = b.val.snd := by
      rcases single a.val.snd b.val.snd equal with equal | atCore
      · exact equal
      · exact (first.2 (Or.inl atCore)).elim
    apply Subtype.ext
    apply SimpleGraph.Dart.ext
    exact Prod.ext (first.1.trans second.1.symm) targets
  have count := Fintype.card_le_of_injective encode oneToOne
  rw [Fintype.card_coe,Fintype.card_coe,size] at count
  exact count

omit [Fintype X] [DecidableEq X] [DecidableRel G.Adj] in
include kept simple three near independent observed single readback in
theorem outside_neighbour (v : V) (member : v ∈ selected) :
    ∃ w, G.Adj (label v) w ∧ ¬ side w := by
  classical
  have away : v ≠ core := fun same => kept (same ▸ member)
  let options := ((H).neighborFinset v).erase core
  have coreMember : core ∈ (H).neighborFinset v :=
    ((H).mem_neighborFinset v core).mpr (near v member).symm
  have size : options.card = 2 := by
    rw [Finset.card_erase_of_mem coreMember,SimpleGraph.card_neighborFinset_eq_degree]
    have value : (H).degree v = 3 :=
      ((H).degree_instance_independent v _ _).trans
        ((NativeSimpleRealization.degree R simple v).trans (three v member))
    omega
  obtain ⟨w,inside⟩ := Finset.card_pos.mp (show 0 < options.card from by omega)
  obtain ⟨off,neighbor⟩ := Finset.mem_erase.mp inside
  have edge : (H).Adj v w := ((H).mem_neighborFinset v w).mp neighbor
  have notSelected : w ∉ selected := fun selectedW =>
    independent v member w selectedW edge
  have original : G.Adj (label v) (label w) := by
    apply (SourceConnectedFibres.outside_adjacency G q core single
      (by rwa [readback v away]) (by rwa [readback w off])).mp
    rwa [observed,readback v away,readback w off]
  refine ⟨label w,original,?_⟩
  change ¬ (q (label w) = core ∨ q (label w) ∈ selected)
  rw [readback w off]
  exact fun bad => bad.elim off notSelected

include sphere degrees kept simple three near independent observed single readback in
theorem mixed (v : V) (member : v ∈ selected) :
    (∃ d : G.Dart, d.fst = label v ∧ dartOrbitFace rotation.toRotationSystem d ∈ faces) ∧
    (∃ d : G.Dart, d.fst = label v ∧ dartOrbitFace rotation.toRotationSystem d ∉ faces) := by
  have away : v ≠ core := fun same => kept (same ▸ member)
  have source : side (label v) := Or.inr (by rwa [readback v away])
  have few := exterior_count R core selected kept simple three near q observed single label
    readback v member
  have low : 5 ≤ G.degree (label v) := by rcases degrees (label v) <;> omega
  exact ⟨SourceRegionFaceSupply.pure_at rotation sphere side (label v) source (by omega),
    SourceRegionFaceSupply.impure_at rotation side (label v)
      (outside_neighbour R core selected kept simple three near independent q observed single
        label readback v member)⟩

include sphere degrees kept simple three near independent observed single injective readback in
theorem bound_and_cover :
    2 * selected.card ≤
        (crossingEdgeFinset (NativeTriangularDual.graph rotation sphere)
          (fun f => f ∈ faces)).card ∧
      ((crossingEdgeFinset (NativeTriangularDual.graph rotation sphere)
          (fun f => f ∈ faces)).card = 2 * selected.card →
        ∀ d ∈ SourceFaceFrontier.exits rotation faces,
          d.fst ∈ selected.image label ∨ d.snd ∈ selected.image label) := by
  have originalIndependent : ∀ u ∈ selected.image label, ∀ v ∈ selected.image label,
      ¬ G.Adj u v := by
    intro u first v second edge
    obtain ⟨a,atA,rfl⟩ := Finset.mem_image.mp first
    obtain ⟨b,atB,rfl⟩ := Finset.mem_image.mp second
    have awayA : a ≠ core := fun same => kept (same ▸ atA)
    have awayB : b ≠ core := fun same => kept (same ▸ atB)
    have different : q (label a) ≠ q (label b) := by
      intro same
      have sameLabels : a = b := (readback a awayA).symm.trans (same.trans (readback b awayB))
      exact edge.ne (congrArg label sameLabels)
    have native := SimpleGraph.map_adj_apply' (f := q) edge different
    rw [observed,readback a awayA,readback b awayB] at native
    exact independent a atA b atB native
  have supplied (x : X) (member : x ∈ selected.image label) :
      (∃ d : G.Dart, d.fst = x ∧ dartOrbitFace rotation.toRotationSystem d ∈ faces) ∧
      (∃ d : G.Dart, d.fst = x ∧ dartOrbitFace rotation.toRotationSystem d ∉ faces) := by
    obtain ⟨v,inside,rfl⟩ := Finset.mem_image.mp member
    exact mixed rotation sphere degrees R core selected kept simple three near independent q
      observed single label readback v inside
  have result := SourceFacePacking.bound_and_cover rotation sphere (NativeFiveSixDual.low degrees)
    faces (selected.image label) originalIndependent (fun x member => (supplied x member).1)
      (fun x member => (supplied x member).2)
  rwa [Finset.card_image_of_injective _ injective] at result

end
end FourColor.SourceEarBoundaryPacking
