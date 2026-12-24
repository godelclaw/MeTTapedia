import MettapediaFourColor.LocalPortRingExit
import MettapediaFourColor.LocalPortCrossEleven
import MettapediaFourColor.LocalPortMomentNative
import MettapediaFourColor.LocalPortRegionSupply

/-!
# Geometric escape from every high vertex incident to a six

Use full planar minimality only in supplying the contracted
map and the local repair laws. The paths in this result follow
the geometry of the original sphere. They carry no assumption
that two independently chosen colourings agree.
-/

namespace FourColor.Augment.Local.Port.Wheel
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence ReferenceEvenWheelExclusion
open MinimalExceptionalEmbedding (rotation)
open EvenWheelBoundaryReading (Index petal)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
local instance ringRefEq (A : Type*) : DecidableEq A := Classical.typeDecidableEq A
local instance ringRefAdj {W : Type*} (H : SimpleGraph W) : DecidableRel H.Adj :=
  Classical.decRel _
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

local instance ringRefN {W : Type*} [Finite W] (H : SimpleGraph W) (v : W) :
    Fintype (H.neighborSet v) :=
  Fintype.ofFinite _

variable {B : Type} [Fintype B] [DecidableEq B] (A : Hypermap B)
  (small : A.MinimalCounterExample) (pt : B)

local instance ringRefF : Fintype (OrbitFace (original A small pt).toRotationSystem) :=
  Fintype.ofFinite _

local notation "G" => dualGraph A small pt
local notation "R" => rotation (original A small pt) (native A small pt)


open CurvatureSixStarSupply FourColor.Augment.Local.Port.Dual

theorem reach_boundary (y : Face (original A small pt)) (hi : 7 ≤ (G).degree y)
    (start : ∃ t, (G).Adj y t ∧ (G).degree t = 6) :
    ∃ z, Ring.Route G y z ∧ 7 ≤ (G).degree z ∧ Ring.Boundary G z := by
  let D := original A small pt
  let sm := native A small pt
  have geo := Native.geometry D sm
  have con := EvenWheelExteriorConnected.ambient_connected D sm
  rcases Ring.route_or_colour geo con (single_side A small pt) (routes_for_claims A small pt)
    hi start (Region.supply A small pt) with ⟨z,p,h⟩|⟨r,ok,_⟩
  · exact ⟨z,p,(Ring.Route.target hi start p).1,h.boundary geo.minimum_degree⟩
  exact False.elim (Moment.Native.impossible D sm r ok)

theorem crossing_or_fork (y : Face (original A small pt)) (hi : 7 ≤ (G).degree y) :
    Ring.Fork G y ∨
      ∃ z, Ring.Route G y z ∧ 7 ≤ (G).degree z ∧ Ring.Boundary G z := by
  by_cases start : ∃ t, (G).Adj y t ∧ (G).degree t = 6
  · exact .inr (reach_boundary A small pt y hi start)
  obtain ⟨u,v,yu,yv,ne,nu,nv,off⟩ := separated_neighbours A small pt y
  have big (w) (edge : (G).Adj y w) (notFive : (G).degree w ≠ 5) : 7 ≤ (G).degree w := by
    have low : 5 ≤ (G).degree w := ReferenceCurvatureLocalization.minimum_degree A small pt w
    have : (G).degree w ≠ 6 := fun h => start ⟨w,edge,h⟩
    omega
  exact .inl ⟨u,v,yu,yv,ne,off,big _ yu nu,big _ yv nv⟩

theorem five_routes :
    5 ≤ (Budget.below G).card ∧
    ∀ y ∈ Budget.below G, 7 ≤ (G).degree y ∧
      (G).degree y + Budget.contacts G y ≤ 11 ∧
      (Ring.Fork G y ∨ ∃ z, Ring.Route G y z ∧ 7 ≤ (G).degree z ∧ Ring.Boundary G z) := by
  obtain ⟨n,a⟩ := eleven_supply A small pt
  refine ⟨n,?_⟩
  intro y m
  obtain ⟨hi,s,_⟩ := a _ m
  exact ⟨hi,s,crossing_or_fork A small pt y hi⟩

end
end FourColor.Augment.Local.Port.Wheel
