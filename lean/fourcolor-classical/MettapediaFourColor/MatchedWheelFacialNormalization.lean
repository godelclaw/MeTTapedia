import MettapediaFourColor.CoreWheelFacialNormalization

/-!
# A triangular native normal form for any actual matched-wheel occurrence

The source occurrence and its connected open boundary supply a faithful
planar quotient carrier. Digon suppression retains original edge identities
and the separate original triangular-face correspondence. The construction
does not require an empty matching or six-valent petals.
-/
namespace FourColor.MatchedWheelFacialNormalization

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalOverlap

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

abbrev Form := NativeFacialNormalization.Form (CoreWheelRemote.graph P) H (fun e => q e.val.fst)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [G.LocallyFinite] in
theorem apart : JointWheelExterior.NoCross (CoreWheelRemote.family P) := by
  intro i j different
  exact (different (Subsingleton.elim i j)).elim

omit [G.LocallyFinite] in
theorem supplied (sphere : SphericalSixStarSupply.Sphere G rotation)
    (boundary : (G.induce (JointWheelExterior.boundary (CoreWheelRemote.family P) ())).Connected) :
    Nonempty ((CoreWheelRemote.graph P).Coloring Color) ∨ Nonempty (Form rotation tri P) := by
  have geometry := JointWheelCarrierPlanar.planar_and_faithful rotation tri sphere
    (CoreWheelRemote.family P) (CoreWheelRemote.separated P) (apart P) (fun _ => boundary)
  have onto := JointWheelCarrierPlanar.label_surjective rotation sphere
    (CoreWheelRemote.family P) (CoreWheelRemote.separated P)
  have inhabited : Nonempty {e : G.Dart // QuotientDartGeometry.keep q e} := by
    obtain ⟨e,_⟩ := onto (q P.hub)
    exact ⟨e⟩
  have exterior := JointWheelExterior.connected (CoreWheelRemote.family P)
    (CoreWheelRemote.separated P) (apart P) sphere.connected (fun _ => boundary)
    (JointWheelCarrierPlanar.exterior_nonempty rotation
      (CoreWheelRemote.family P) (CoreWheelRemote.separated P))
  have connected := JointWheelCarrierConnected.connected (CoreWheelRemote.family P)
    (CoreWheelRemote.separated P) rotation tri (apart P) sphere.cyclic exterior inhabited
  exact NativeFacialNormalization.normalize (CoreWheelRemote.graph P) H (fun e => q e.val.fst)
    (QuotientDartGeometry.label_node _ _ _) onto geometry.2
    (QuotientDartGeometry.realizes_adjacency _ _ _) (QuotientDartGeometry.plain _ _ _)
    (QuotientDartGeometry.loopless _ _ _) connected geometry.1
    (CoreWheelNormalization.short_faces rotation tri q)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [G.LocallyFinite] in
variable [Finite V] in
theorem strict_darts (F : Form rotation tri P) : Nat.card F.Dart < Nat.card G.Dart :=
  F.size_le.trans_lt (JointWheelQuotient.strict_darts
    (CoreWheelRemote.family P) (CoreWheelRemote.separated P) ())

omit [G.LocallyFinite] in
theorem reconstruct (sphere : SphericalSixStarSupply.Sphere G rotation)
    (boundary : (G.induce (JointWheelExterior.boundary (CoreWheelRemote.family P) ())).Connected)
    (F : Form rotation tri P) (k : F.Dart → Color) (proper : F.map.GraphColoring k) :
    ∃ C : (CoreWheelRemote.graph P).Coloring Color, ∃ full : G.Coloring Color,
      (∀ e, C (q (F.projection e).val.fst) = k e) ∧
      (∀ v, (∀ j, v ≠ P.petal j) → full v = C (q v)) := by
  have faithful := (JointWheelCarrierPlanar.planar_and_faithful rotation tri sphere
    (CoreWheelRemote.family P) (CoreWheelRemote.separated P) (apart P) (fun _ => boundary)).2
  obtain ⟨C,observed⟩ := NativeDigonNormalization.reconstruct (CoreWheelRemote.graph P) H
    (fun e => q e.val.fst) F.toForm (fun a b same => (faithful a b).mpr same) k proper
  exact ⟨C,JointWheelReconstruction.reconstruct (CoreWheelRemote.family P)
    (CoreWheelRemote.separated P) C,observed,fun v kept =>
      JointWheelReconstruction.reconstruct_unchanged (CoreWheelRemote.family P)
        (CoreWheelRemote.separated P) C v (fun _ j => kept j)⟩

end
end FourColor.MatchedWheelFacialNormalization
