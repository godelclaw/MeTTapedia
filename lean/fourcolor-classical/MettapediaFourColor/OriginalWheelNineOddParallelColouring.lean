import MettapediaFourColor.OriginalWheelEightOddColouring
import MettapediaFourColor.ParallelNoFourColouring

/-!
# Three absorbed pentagons close an actual parallel wheel entry without fours

Exact original labels bound the remaining odd vertices by nine. An actual
parallel pair at the retained marker supplies both literal caps. Without
four-valent fringe vertices their budgets strictly drop into the closed
eight-odd domain. One complete joint cap colouring reconstructs the native
input and then the entire original source.
-/
namespace FourColor.OriginalWheelNineOddParallelColouring
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness OriginalWheelFacialEntry

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] (source : Data G)
  (sphere : SphericalSixStarSupply.Sphere G source)
  (degrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6)
  (entry : Entry source)

local instance : Finite entry.normal.Dart := entry.normal.finite
local instance : Fintype entry.normal.Dart := Fintype.ofFinite _
local instance : DecidableEq entry.normal.Dart := entry.normal.decEq
local instance : Finite (plain source entry).normal.Dart := entry.normal.finite
local instance : Fintype (plain source entry).normal.Dart := Fintype.ofFinite _
local instance : DecidableEq (plain source entry).normal.Dart := entry.normal.decEq

local notation "P" => CoreWheelEntry.occurrence source entry.geometry entry.point entry.six
  entry.profile (by decide : Even (1+5))
local notation "R" => rotation source entry
local notation "L" => NativeWheelCurvature.labels source entry.geometry entry.point entry.six
  entry.profile (by decide) entry.normal.toForm sphere
local notation "c" => Equiv.symm L
  (CoreWheelRemote.quotient P (MatchedWheelOccurrence.Data.hub P))
local notation "outer" => OriginalWheelNativeSphere.point source (plain source entry)

include sphere degrees in
theorem native_colour
    (three : 3 ≤ (OriginalWheelEightOddColouring.absorbed source entry).card)
    (profile : ∀ v, v ≠ c → EulerianSphere.degree R v = 3 ∨
      EulerianSphere.degree R v = 5 ∨ EulerianSphere.degree R v = 6)
    (a b : (R).D) (atCore : (R).vertOf a = c)
    (sameSource : (R).vertOf a = (R).vertOf b)
    (sameTarget : (R).vertOf ((R).alpha a) = (R).vertOf ((R).alpha b))
    (different : (R).edgeOf a ≠ (R).edgeOf b) : (rotationPrimalGraph R).Colorable 4 := by
  have frame := NativeWheelCurvature.frame source entry.geometry entry.point entry.six
    entry.profile (by decide) entry.normal.toForm outer sphere degrees c
    ((L).apply_symm_apply _)
  have count := OriginalWheelEightOddColouring.joint_count source sphere degrees entry
  apply ParallelNoFourColouring.supplied R a b sameSource sameTarget
    (OriginalWheelNativeSphere.geometry source (plain source entry)) different
  · apply frame.1
    intro same
    exact ((R).no_self_loops a) (atCore.trans same.symm)
  · rw [atCore]
    exact fun v away _ => profile v away
  · rw [atCore]
    exact frame.2.1
  · rw [atCore]
    omega

include sphere degrees in
theorem supplied
    (three : 3 ≤ (OriginalWheelEightOddColouring.absorbed source entry).card)
    (profile : ∀ v, v ≠ c → EulerianSphere.degree R v = 3 ∨
      EulerianSphere.degree R v = 5 ∨ EulerianSphere.degree R v = 6)
    (a b : (R).D) (atCore : (R).vertOf a = c)
    (sameSource : (R).vertOf a = (R).vertOf b)
    (sameTarget : (R).vertOf ((R).alpha a) = (R).vertOf ((R).alpha b))
    (different : (R).edgeOf a ≠ (R).edgeOf b) : G.Colorable 4 := by
  have colour := native_colour source sphere degrees entry three profile a b atCore
    sameSource sameTarget different
  obtain ⟨whole,_⟩ := OriginalWheelNativeDomain.reconstruct source sphere entry colour.some
  exact ⟨whole⟩

end
end FourColor.OriginalWheelNineOddParallelColouring
