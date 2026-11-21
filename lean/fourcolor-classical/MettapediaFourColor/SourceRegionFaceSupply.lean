import MettapediaFourColor.SourceRegionFrontier

/-!
# Original degree and exterior incidence supply an internal triangle

If more than half the neighbours of a region vertex lie inside the
region, two consecutive inside neighbours supply a wholly internal
triangle. The proof uses the actual source darts and triangular facial
return, without prescribing a boundary order or assuming a disk chart.
-/
namespace FourColor.SourceRegionFaceSupply

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24PlanarBondBoundaryOrder EulerianSphere
open GoertzelV24HexFaceRungType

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
local notation "F" => SourceRegionEuler.faces rotation side

def outsideDarts (v : V) : Finset G.Dart :=
  Finset.univ.filter (fun d => d.fst = v ∧ ¬ side d.snd)

include sphere in
theorem pure_at (v : V) (member : side v)
    (majority : 2 * (outsideDarts (G := G) side v).card < G.degree v) :
    ∃ d : G.Dart, d.fst = v ∧ dartOrbitFace R d ∈ F := by
  let good : Finset G.Dart := Finset.univ.filter (fun d => d.fst = v ∧ side d.snd)
  let bad := outsideDarts (G := G) side v
  have partition : good.card + bad.card = G.degree v := by
    have count := Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter (fun d : G.Dart => d.fst = v)) (fun d => side d.snd)
    simpa only [Finset.filter_filter,good,bad,outsideDarts,
      SimpleGraph.dart_fst_fiber_card_eq_degree] using count
  by_contra absent
  push Not at absent
  have notPure (d : G.Dart) (source : d.fst = v) : dartOrbitFace R d ∉ F :=
    absent d source
  let next (d : G.Dart) : G.Dart := (R).alpha ((R).phi ((R).phi d))
  have nextSource (d : G.Dart) : (next d).fst = d.fst := by
    have back := congrArg (fun e : G.Dart => e.fst)
      (EulerianDartGeometry.triangular R (ofSimple rotation sphere) d)
    change ((R).rho (next d)).fst = d.fst at back
    exact ((R).vert_rho (next d)).symm.trans back
  have two (d : G.Dart) : ((R).phi d).fst = d.snd := (R).vert_rho _
  have cannot (d : G.Dart) (source : d.fst = v) (within : side d.snd) :
      ¬ side (next d).snd := by
    intro third
    apply notPure d source
    apply (mem_orbitFacesAllOnSide_iff R side _).mpr
    intro e onFace
    have occurs : e ∈ (R).faceOrbit d := by
      rw [← orbitFaceDarts_dartOrbitFace_eq_faceOrbit]
      exact onFace
    obtain ⟨k,bound,value⟩ := (faceOrbit_isCycleOn R d).exists_pow_eq
      ((R).mem_faceOrbit_self d) occurs
    have length := (ofSimple rotation sphere).triangles (dartOrbitFace R d)
    rw [orbitFaceDarts_dartOrbitFace_eq_faceOrbit] at length
    rw [length] at bound
    interval_cases k
    · have equal : d = e := by simpa using value
      change side e.fst
      rw [← equal,source]
      exact member
    · have equal : (R).phi d = e := by simpa using value
      change side e.fst
      rw [← equal,two]
      exact within
    · have equal : (R).phi ((R).phi d) = e := by simpa [pow_two] using value
      change side e.fst
      rw [← equal]
      exact third
  let encode : ↥good → ↥bad := fun d => ⟨next d.val,by
    obtain ⟨source,within⟩ := (Finset.mem_filter.mp d.property).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (nextSource d.val).trans source,cannot d.val source within⟩⟩
  have injective : Function.Injective encode := by
    intro a b same
    apply Subtype.ext
    have equal := congrArg (fun d : ↥bad => d.val) same
    exact (R).phi.injective ((R).phi.injective ((R).alpha.injective equal))
  have bound := Fintype.card_le_of_injective encode injective
  rw [Fintype.card_coe,Fintype.card_coe] at bound
  change good.card ≤ bad.card at bound
  change 2 * bad.card < G.degree v at majority
  omega

theorem impure_at (v : V) (outside : ∃ w, G.Adj v w ∧ ¬ side w) :
    ∃ d : G.Dart, d.fst = v ∧ dartOrbitFace R d ∉ F := by
  obtain ⟨w,edge,away⟩ := outside
  let d : G.Dart := ⟨(v,w),edge⟩
  refine ⟨d,rfl,?_⟩
  intro pure
  have all := (mem_orbitFacesAllOnSide_iff R side _).mp pure
  have next : (R).phi d ∈ orbitFaceDarts R (dartOrbitFace R d) :=
    (mem_orbitFaceDarts_iff R _ _).mpr (dartOrbitFace_phi_eq R d)
  have atNext : ((R).phi d).fst = w := (R).vert_rho _
  exact away (atNext ▸ all _ next)

include sphere in
theorem mixed_at (v : V) (member : side v) (low : 5 ≤ G.degree v)
    (few : (outsideDarts (G := G) side v).card ≤ 2)
    (outside : ∃ w, G.Adj v w ∧ ¬ side w) :
    v ∈ SourceRegionFrontier.boundary rotation side :=
  SourceFaceFrontier.mixed_mem rotation sphere F v
    (pure_at rotation sphere side v member (by omega))
    (impure_at rotation side v outside)

end
end FourColor.SourceRegionFaceSupply
