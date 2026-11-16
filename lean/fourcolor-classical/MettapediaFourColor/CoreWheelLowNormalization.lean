import MettapediaFourColor.CoreWheelAdjacentDigons
import MettapediaFourColor.CoreWheelNormalization
import MettapediaFourColor.PrescribedDigonNormalization
import MettapediaFourColor.NativeProjectionDegree
import MettapediaFourColor.NativeTriangularRealization

/-!
# Geometric wheel normalization supplies an actual low native vertex

The two incident source triangles supply prescribed deletions at a free
wheel vertex. Normalization retains both exclusions. Its actual native star
injects into the original star with those two incidences removed. Thus an
original degree at most six supplies native degree at most four, without
assuming that the normalized edge set is simple.
-/
namespace FourColor.CoreWheelLowNormalization

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] [G.LocallyFinite]
  (rotation : Data G) (geometry : WheelGeometricDomain.Data rotation)
  {n : ℕ} (d : G.Dart) (degree : G.degree d.fst = n + 5)
  (profile : ∀ i : EvenWheelBoundaryReading.Index n,
    G.degree (EvenWheelBoundaryReading.petal rotation d i) = 6)
  (even : Even (n + 5))

local notation "P" => CoreWheelEntry.occurrence rotation geometry d degree profile even
local notation "q" => CoreWheelRemote.quotient P
local notation "H" => QuotientDartGeometry.carrier rotation geometry.triangular q

abbrev originalDart (i : EvenWheelBoundaryReading.Index n) :=
  QuotientDigonDeletion.liveDart q
    (CoreWheelNativeDigon.petalDart rotation geometry d degree profile even i)
    (CoreWheelNativeDigon.live rotation geometry d degree profile even i)

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem source_pair (i : EvenWheelBoundaryReading.Index n) :
    let a := originalDart rotation geometry d degree profile even i
    ((H).edge a).val.fst = (P).free i ∧ ((H).face a).val.fst = (P).free i ∧
      ((H).edge a).val ≠ ((H).face a).val := by
  have guards := CoreWheelNativeDigon.face_guards rotation geometry d degree profile even i
  refine ⟨rfl,?_,?_⟩
  · rw [QuotientDigonDeletion.face_first rotation geometry.triangular q
      (CoreWheelNativeDigon.petalDart rotation geometry d degree profile even i)
      (CoreWheelNativeDigon.live rotation geometry d degree profile even i) guards.1]
    exact QuotientDigonDeletion.original_face_source rotation _
  · intro same
    exact QuotientDigonDeletion.face_other_edge rotation geometry.triangular q
      (CoreWheelNativeDigon.petalDart rotation geometry d degree profile even i)
      (CoreWheelNativeDigon.live rotation geometry d degree profile even i) guards.1
      (Subtype.ext same.symm)

theorem prescribed (sphere : SphericalSixStarSupply.Sphere G rotation)
    (i : EvenWheelBoundaryReading.Index n) :
    Nonempty ((CoreWheelRemote.graph P).Coloring Color) ∨
      ∃ F : CoreWheelNormalization.Form rotation geometry d degree profile even, ∀ e,
        F.projection e ≠ (H).edge (originalDart rotation geometry d degree profile even i) ∧
        F.projection e ≠ (H).face (originalDart rotation geometry d degree profile even i) := by
  have native := JointWheelCarrierPlanar.planar_and_faithful rotation geometry.triangular sphere
    (CoreWheelRemote.family P) (CoreWheelRemote.separated P)
    (CoreWheelNativeDigon.apart rotation geometry d degree profile even)
    (fun _ => CoreWheelNativeDigon.boundary rotation geometry d degree profile even)
  have onto := JointWheelCarrierPlanar.label_surjective rotation sphere
    (CoreWheelRemote.family P) (CoreWheelRemote.separated P)
  have inhabited : Nonempty {e : G.Dart // QuotientDartGeometry.keep q e} := by
    obtain ⟨e,_⟩ := onto (q d.fst)
    exact ⟨e⟩
  have exterior := JointWheelExterior.connected (CoreWheelRemote.family P)
    (CoreWheelRemote.separated P)
    (CoreWheelNativeDigon.apart rotation geometry d degree profile even) sphere.connected
    (fun _ => CoreWheelNativeDigon.boundary rotation geometry d degree profile even)
    (JointWheelCarrierPlanar.exterior_nonempty rotation
      (CoreWheelRemote.family P) (CoreWheelRemote.separated P))
  have connected := JointWheelCarrierConnected.connected (CoreWheelRemote.family P)
    (CoreWheelRemote.separated P) rotation geometry.triangular
    (CoreWheelNativeDigon.apart rotation geometry d degree profile even)
    sphere.cyclic exterior inhabited
  have guards := CoreWheelNativeDigon.face_guards rotation geometry d degree profile even i
  exact PrescribedDigonNormalization.after_pair (CoreWheelRemote.graph P) H
    (QuotientDartGeometry.plain rotation geometry.triangular q)
    (originalDart rotation geometry d degree profile even i) (fun e => q e.val.fst)
    (QuotientDartGeometry.label_node _ _ _) onto native.2
    (QuotientDartGeometry.realizes_adjacency _ _ _)
    (QuotientDartGeometry.loopless _ _ _) connected native.1
    (CoreWheelNormalization.short_faces rotation geometry.triangular q)
    (QuotientDigonDeletion.face_returns rotation geometry.triangular q
      (CoreWheelNativeDigon.petalDart rotation geometry d degree profile even i)
      (CoreWheelNativeDigon.live rotation geometry d degree profile even i) guards.1 guards.2)
    (QuotientDigonDeletion.face_other_edge rotation geometry.triangular q
      (CoreWheelNativeDigon.petalDart rotation geometry d degree profile even i)
      (CoreWheelNativeDigon.live rotation geometry d degree profile even i) guards.1)
    (CoreWheelAdjacentDigons.opposite_returns rotation geometry d degree profile even i)

variable (F : CoreWheelNormalization.Form rotation geometry d degree profile even)

local instance : Finite F.Dart := F.finite
local instance : Fintype F.Dart := Fintype.ofFinite _
local instance : DecidableEq F.Dart := F.decEq

theorem native_degree (sphere : SphericalSixStarSupply.Sphere G rotation)
    (i : EvenWheelBoundaryReading.Index n)
    (missing : ∀ e,
      F.projection e ≠ (H).edge (originalDart rotation geometry d degree profile even i) ∧
      F.projection e ≠ (H).face (originalDart rotation geometry d degree profile even i))
    (outer point : F.Dart) (at_free : q (F.projection point).val.fst = q ((P).free i)) :
    EulerianSphere.degree (NativeTriangularRealization.rotation F outer)
      ((NativeTriangularRealization.rotation F outer).vertOf point) + 2 ≤
        G.degree ((P).free i) := by
  let R := NativeTriangularRealization.rotation F outer
  let projection (e : F.Dart) : G.Dart := (F.projection e).val
  have injective : Function.Injective projection := by
    intro x y same
    exact F.injective (Subtype.ext same)
  have faithful := (JointWheelCarrierPlanar.planar_and_faithful rotation geometry.triangular
    sphere (CoreWheelRemote.family P) (CoreWheelRemote.separated P)
    (CoreWheelNativeDigon.apart rotation geometry d degree profile even)
    (fun _ => CoreWheelNativeDigon.boundary rotation geometry d degree profile even)).2
  have away := JointWheelQuotient.quotient_free_ne_hub
    (CoreWheelRemote.family P) (CoreWheelRemote.separated P) () i
  have based (e : F.Dart) (same : R.vertOf e = R.vertOf point) :
      (projection e).fst = (P).free i := by
    have related := (NativeTriangularRealization.node_projection F outer e point).mp same
    have labels := ((faithful _ _).mp related).trans at_free
    exact (CoreRemoteQuotient.singleton q (P).hub (CoreWheelRemote.single_core P)
      away labels.symm).symm
  obtain ⟨first,second,distinct⟩ := source_pair rotation geometry d degree profile even i
  exact NativeProjectionDegree.two_missing G R point ((P).free i) projection injective based
    ((H).edge (originalDart rotation geometry d degree profile even i)).val
    ((H).face (originalDart rotation geometry d degree profile even i)).val
    first second distinct (fun e same => (missing e).1 (Subtype.ext same))
    (fun e same => (missing e).2 (Subtype.ext same))

omit F in
theorem supplied_low (sphere : SphericalSixStarSupply.Sphere G rotation)
    (upper : ∀ v, G.degree v ≤ 6) (i : EvenWheelBoundaryReading.Index n) :
    Nonempty ((CoreWheelRemote.graph P).Coloring Color) ∨
      ∃ F : CoreWheelNormalization.Form rotation geometry d degree profile even,
        ∃ point : F.Dart,
          q (F.projection point).val.fst = q ((P).free i) ∧
          q (F.projection (F.map.edge point)).val.fst = q (P).hub ∧
          ∀ outer : F.Dart, EulerianSphere.degree
            (NativeTriangularRealization.rotation F outer)
            ((NativeTriangularRealization.rotation F outer).vertOf point) ≤ 4 := by
  rcases prescribed rotation geometry d degree profile even sphere i with solved | normalized
  · exact Or.inl solved
  · obtain ⟨F,missing⟩ := normalized
    have away := JointWheelQuotient.quotient_free_ne_hub
      (CoreWheelRemote.family P) (CoreWheelRemote.separated P) () i
    have petal := JointWheelQuotient.quotient_petal
      (CoreWheelRemote.family P) (CoreWheelRemote.separated P) () i
    have adjacent : (CoreWheelRemote.graph P).Adj (q ((P).free i)) (q (P).hub) := by
      have edge := SimpleGraph.map_adj_apply' (f := q) ((P).free_adj i).symm
        (fun same => away (same.trans petal))
      change (G.map q).Adj (q ((P).free i)) (q (P).hub)
      rw [← (show q ((P).petal i) = q (P).hub from petal)]
      exact edge
    obtain ⟨point,at_free,at_core⟩ := (F.edges _ _).mp adjacent
    refine Or.inr ⟨F,point,at_free,at_core,?_⟩
    intro outer
    have loss := native_degree rotation geometry d degree profile even F sphere i missing
      outer point at_free
    have bound := upper ((P).free i)
    omega

end
end FourColor.CoreWheelLowNormalization
