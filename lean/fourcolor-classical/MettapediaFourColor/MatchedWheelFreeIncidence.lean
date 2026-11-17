import MettapediaFourColor.MatchedWheelFacialCounts

/-!
# Every designated free wheel vertex loses at least two incidences

Both original faces beside its petal edge have their third vertex in the
contracted cluster. They supply two different outgoing digon darts at the
free vertex. Faithful triangular normalization removes those incidences.
The argument applies to arbitrary matched wheels and retains all actual
edge and face identities.
-/
namespace FourColor.MatchedWheelFreeIncidence

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalOverlap MatchedWheelFacialCounts

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] [G.LocallyFinite]
  (rotation : Data G) (tri : Triangular rotation) (P : MatchedWheelOccurrence.Data G)

local notation "q" => CoreWheelRemote.quotient P
local notation "H" => QuotientDartGeometry.carrier rotation tri q
local notation "φ" => Hypermap.face (QuotientDartGeometry.original rotation)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [G.LocallyFinite] in
theorem neighbour_cluster (i : Fin (P.n + 2)) (v : V) (edge : G.Adj (P.petal i) v)
    (different : v ≠ P.free i) : v ∈ P.cluster := by
  by_cases hub : v = P.hub
  · exact hub ▸ P.hub_mem_cluster
  by_cases rim : ∃ j, v = P.petal j
  · obtain ⟨j,rfl⟩ := rim
    exact P.petal_mem_cluster j
  rcases P.attachments i v edge hub (by simpa only [not_exists] using rim) with hat | free
  · exact P.hat_mem_cluster hat
  · exact (different free).elim

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [G.LocallyFinite] in
theorem cluster_label (v : V) (member : v ∈ P.cluster) : q v = q P.hub :=
  (JointWheelQuotient.quotient_eq_hub_iff
    (CoreWheelRemote.family P) (CoreWheelRemote.separated P) () v).mpr member

def petalDart (i : Fin (P.n + 2)) : G.Dart := ⟨(P.petal i,P.free i),P.free_adj i⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [G.LocallyFinite] in
theorem live (i : Fin (P.n + 2)) : QuotientDartGeometry.keep q (petalDart P i) := by
  change q (P.petal i) ≠ q (P.free i)
  rw [cluster_label P _ (P.petal_mem_cluster i)]
  exact (JointWheelQuotient.quotient_free_ne_hub
    (CoreWheelRemote.family P) (CoreWheelRemote.separated P) () i).symm

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [G.LocallyFinite] in
include tri in
theorem guards (i : Fin (P.n + 2)) :
    QuotientDartGeometry.keep q (φ (petalDart P i)) ∧
      ¬ QuotientDartGeometry.keep q (φ (φ (petalDart P i))) := by
  let x := petalDart P i
  have edge : G.Adj (P.petal i) (φ x).snd := by
    have raw := (φ (φ x)).adj.symm
    simpa only [QuotientDigonDeletion.original_face_source,
      second_target rotation tri,x,petalDart] using raw
  have different : (φ x).snd ≠ P.free i := by
    intro same
    exact (φ x).adj.ne ((QuotientDigonDeletion.original_face_source rotation x).trans same.symm)
  have label := cluster_label P _ (neighbour_cluster P i _ edge different)
  constructor
  · change q (φ x).fst ≠ q (φ x).snd
    rw [QuotientDigonDeletion.original_face_source,label]
    exact JointWheelQuotient.quotient_free_ne_hub
      (CoreWheelRemote.family P) (CoreWheelRemote.separated P) () i
  · intro kept
    apply kept
    rw [QuotientDigonDeletion.original_face_source,second_target rotation tri]
    exact label.trans (cluster_label P _ (P.petal_mem_cluster i)).symm

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [G.LocallyFinite] in
include tri in
theorem opposite_returns (i : Fin (P.n + 2)) :
    let a := QuotientDigonDeletion.liveDart q (petalDart P i) (live P i)
    (H).face ((H).face ((H).edge a)) = (H).edge a := by
  let x := petalDart P i
  let y := φ (φ x.symm)
  have target : y.snd = P.free i := second_target rotation tri x.symm
  have edge : G.Adj (P.petal i) (φ x.symm).snd := by
    have raw := (φ x.symm).adj
    simpa only [QuotientDigonDeletion.original_face_source,x,petalDart,
      SimpleGraph.Dart.symm,Prod.swap] using raw
  have different : (φ x.symm).snd ≠ P.free i := by
    intro same
    exact y.adj.ne ((QuotientDigonDeletion.original_face_source rotation (φ x.symm)).trans
      (same.trans target.symm))
  have label := cluster_label P _ (neighbour_cluster P i _ edge different)
  have source : q y.fst = q P.hub := by
    rw [QuotientDigonDeletion.original_face_source]
    exact label
  have keepY : QuotientDartGeometry.keep q y := by
    change q y.fst ≠ q y.snd
    rw [source,target]
    exact (JointWheelQuotient.quotient_free_ne_hub
      (CoreWheelRemote.family P) (CoreWheelRemote.separated P) () i).symm
  have next : φ y = x.symm := QuotientDartGeometry.triangular rotation tri x.symm
  have first : QuotientDartGeometry.keep q (φ y) := by
    rw [next]
    exact (live P i).symm
  have last : ¬ QuotientDartGeometry.keep q (φ (φ y)) := by
    rw [next]
    intro kept
    apply kept
    rw [QuotientDigonDeletion.original_face_source]
    exact (cluster_label P _ (P.petal_mem_cluster i)).trans label.symm
  have observed : (H).face (QuotientDigonDeletion.liveDart q y keepY) =
      (H).edge (QuotientDigonDeletion.liveDart q x (live P i)) := by
    apply Subtype.ext
    exact (QuotientDigonDeletion.face_first rotation tri q y keepY first).trans next
  dsimp only
  rw [← observed]
  exact congrArg (H).face (QuotientDigonDeletion.face_returns rotation tri q y keepY first last)

omit [G.LocallyFinite] in
include tri in
theorem free_digons_at_least_two (i : Fin (P.n + 2)) :
    2 ≤ (MatchedWheelFacialCounts.digons rotation tri P (P.free i)).card := by
  let a := QuotientDigonDeletion.liveDart q (petalDart P i) (live P i)
  have available := guards rotation tri P i
  have two := QuotientDigonDeletion.face_returns rotation tri q
    (petalDart P i) (live P i) available.1 available.2
  have different : (H).edge a ≠ (H).face a :=
    Ne.symm (QuotientDigonDeletion.face_other_edge rotation tri q
      (petalDart P i) (live P i) available.1)
  have first : (H).edge a ∈ MatchedWheelFacialCounts.digons rotation tri P (P.free i) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,opposite_returns rotation tri P i,rfl⟩
  have second : (H).face a ∈ MatchedWheelFacialCounts.digons rotation tri P (P.free i) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,congrArg (H).face two,?_⟩
    have value := QuotientDigonDeletion.face_first rotation tri q
      (petalDart P i) (live P i) available.1
    rw [value,QuotientDigonDeletion.original_face_source]
    rfl
  have contained : {(H).edge a,(H).face a} ⊆
      MatchedWheelFacialCounts.digons rotation tri P (P.free i) :=
    by simpa only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
      using And.intro first second
  exact (Finset.card_pair different).symm.trans_le (Finset.card_le_card contained)

variable (N : MatchedWheelFacialNormalization.Form rotation tri P)
local instance : Finite N.Dart := N.finite
local instance : Fintype N.Dart := Fintype.ofFinite _
local instance : DecidableEq N.Dart := N.decEq

include tri in
theorem native_low (sphere : SphericalSixStarSupply.Sphere G rotation)
    (boundary : (G.induce (JointWheelExterior.boundary (CoreWheelRemote.family P) ())).Connected)
    (outer point : N.Dart) (i : Fin (P.n + 2))
    (atFree : q (N.projection point).val.fst = q (P.free i))
    (old : G.degree (P.free i) ≤ 6) :
    EulerianSphere.degree (NativeTriangularRealization.rotation N.toForm outer)
      ((NativeTriangularRealization.rotation N.toForm outer).vertOf point) ≤ 4 := by
  have away := JointWheelQuotient.quotient_free_ne_hub
    (CoreWheelRemote.family P) (CoreWheelRemote.separated P) () i
  have balance := MatchedWheelFacialCounts.degree_balance rotation tri P N sphere boundary
    outer point (P.free i) away atFree
  have loss := free_digons_at_least_two rotation tri P i
  omega

end
end FourColor.MatchedWheelFreeIncidence
