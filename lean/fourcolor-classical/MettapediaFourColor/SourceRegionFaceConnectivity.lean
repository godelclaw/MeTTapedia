import MettapediaFourColor.SourceFaceStarConnectivity
import MettapediaFourColor.SourceRegionEuler

/-!
# Nonbranching and complete internal edges connect the actual pure faces

Connected original region paths lift through pure triangles. Local
selected facial stars are connected by the unique-exit law, so the lift
uses actual dual edges and preserves the whole region. The proof permits
arbitrary region size and does not choose a contour in advance.
-/
namespace FourColor.SourceRegionFaceConnectivity

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24PlanarBondBoundaryOrder

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] (rotation : Data G)
  (sphere : SphericalSixStarSupply.Sphere G rotation) (side : V → Prop)

local notation "R" => rotation.toRotationSystem
local notation "H" => NativeTriangularDual.graph rotation sphere
local notation "faces" => SourceRegionEuler.faces rotation side
local notation "J" => SimpleGraph.induce (faces : Set (OrbitFace R)) H

include sphere in
theorem preconnected (inside : (G.induce {v | side v}).Connected)
    (unique : Set.InjOn (fun d : G.Dart => d.fst) (SourceFaceFrontier.exits rotation faces))
    (covered : ∀ u v, side u → side v → ∀ edge : G.Adj u v,
      dartOrbitFace R (⟨(u,v),edge⟩ : G.Dart) ∈ faces ∨
        dartOrbitFace R (⟨(v,u),edge.symm⟩ : G.Dart) ∈ faces) : (J).Preconnected := by
  intro f g
  obtain ⟨d,atFirst⟩ := Quotient.exists_rep f.val
  obtain ⟨e,atLast⟩ := Quotient.exists_rep g.val
  change dartOrbitFace R d = f.val at atFirst
  change dartOrbitFace R e = g.val at atLast
  have first : dartOrbitFace R d ∈ faces := atFirst ▸ f.property
  have last : dartOrbitFace R e ∈ faces := atLast ▸ g.property
  have pureFirst := (mem_orbitFacesAllOnSide_iff R side _).mp first
  have pureLast := (mem_orbitFacesAllOnSide_iff R side _).mp last
  have insideFirst : side d.fst := pureFirst d ((mem_orbitFaceDarts_iff R _ _).mpr rfl)
  have insideLast : side e.fst := pureLast e ((mem_orbitFaceDarts_iff R _ _).mpr rfl)
  let visits (v : V) : Prop := ∃ a : G.Dart, a.fst = v ∧
    ∃ selected : dartOrbitFace R a ∈ faces, (J).Reachable f ⟨dartOrbitFace R a,selected⟩
  have initial : visits d.fst := by
    refine ⟨d,rfl,first,?_⟩
    have same : (⟨dartOrbitFace R d,first⟩ : {f : OrbitFace R // f ∈ faces}) = f :=
      Subtype.ext atFirst
    rw [same]
  have across (a b : G.Dart) (sameFace : dartOrbitFace R a = dartOrbitFace R b)
      (selectedA : dartOrbitFace R a ∈ faces) (selectedB : dartOrbitFace R b ∈ faces)
      (old : visits a.fst) : visits b.fst := by
    obtain ⟨r,source,selected,reachable⟩ := old
    have localPath := SourceFaceStarConnectivity.supplied rotation sphere faces unique
      r a source selected selectedA
    have next := reachable.trans localPath
    have equal : (⟨dartOrbitFace R a,selectedA⟩ : {f : OrbitFace R // f ∈ faces}) =
        ⟨dartOrbitFace R b,selectedB⟩ := Subtype.ext sameFace
    rw [equal] at next
    exact ⟨b,rfl,selectedB,next⟩
  have move (a b : {v | side v}) (edge : G.Adj a.val b.val) (old : visits a.val) :
      visits b.val := by
    let dart : G.Dart := ⟨(a.val,b.val),edge⟩
    rcases covered a.val b.val a.property b.property edge with forward | backward
    · change dartOrbitFace R dart ∈ faces at forward
      have nextAt : ((R).phi dart).fst = b.val := (R).vert_rho _
      have selected : dartOrbitFace R ((R).phi dart) ∈ faces := by
        simpa only [dartOrbitFace_phi_eq] using forward
      have result := across dart ((R).phi dart) (dartOrbitFace_phi_eq R dart).symm
        forward selected old
      rwa [nextAt] at result
    · change dartOrbitFace R dart.symm ∈ faces at backward
      have firstAt : ((R).phi dart.symm).fst = a.val := (R).vert_rho _
      have selected : dartOrbitFace R ((R).phi dart.symm) ∈ faces := by
        simpa only [dartOrbitFace_phi_eq] using backward
      have current : visits ((R).phi dart.symm).fst := firstAt ▸ old
      exact across ((R).phi dart.symm) dart.symm (dartOrbitFace_phi_eq R dart.symm)
        selected backward current
  have route (a b : {v | side v}) (reachable : (G.induce {v | side v}).Reachable a b) :
      visits a.val → visits b.val := by
    have path := (SimpleGraph.reachable_iff_reflTransGen _ _).mp reachable
    clear reachable
    induction path with
    | refl => exact id
    | tail _ edge ih => exact fun previous => move _ _ edge (ih previous)
  obtain ⟨r,source,selected,reachable⟩ := route ⟨d.fst,insideFirst⟩ ⟨e.fst,insideLast⟩
    (inside _ _) initial
  have finalPath :=
    SourceFaceStarConnectivity.supplied rotation sphere faces unique r e source selected last
  have result := reachable.trans finalPath
  have equal : (⟨dartOrbitFace R e,last⟩ : {f : OrbitFace R // f ∈ faces}) = g :=
    Subtype.ext atLast
  rwa [equal] at result

end
end FourColor.SourceRegionFaceConnectivity
