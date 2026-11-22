import MettapediaFourColor.FiveRimLowerThreeRim
import MettapediaFourColor.NativeSimpleRealization
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# The five-valent fringe of an eight-hub contains no triangle

Deleting the hub gives an actual disk whose eight boundary vertices
have degree four. Boundary chord descent identifies their induced graph
with the even cycle. Its two-colouring excludes a fringe triangle.
Only minimum degree three is required away from the hub.
-/
namespace FourColor.NativeEightHubTriangleExclusion

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness EulerianSphere

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (simple : NativeSimpleCore.Simple R)
  (geometry : Geometry R) (core : V) (hub : degree R core = 8)
  (fringe : ∀ v, (rotationPrimalGraph R).Adj core v → degree R v = 5)
  (minimum : ∀ v, v ≠ core → 3 ≤ degree R v)

local notation "G" => rotationPrimalGraph R
local notation "back" => NativeSimpleRealization.data R simple

include simple geometry hub fringe minimum in
theorem supplied (a b c : V) (first : (G).Adj core a) (second : (G).Adj core b)
    (third : (G).Adj core c) (ab : (G).Adj a b) (ac : (G).Adj a c)
    (bc : (G).Adj b c) : False := by
  let d : (G).Dart := ⟨(core,a),first⟩
  have count (v : V) : (G).degree v = degree R v :=
    ((G).degree_instance_independent v _ _).trans (NativeSimpleRealization.degree R simple v)
  have arity : (G).degree d.fst = 3 + 5 := (count core).trans hub
  have sphere := NativeSimpleRealization.sphere R simple geometry
  let tri := EulerianDartGeometry.triangular (back).toRotationSystem
    (EulerianSphere.ofSimple back sphere)
  have lower (v : V) (away : v ≠ d.fst) : 3 ≤ (G).degree v := by
    rw [count]
    exact minimum v away
  have five (i : Fin 8) : (G).degree (PuncturedStarReturns.rim back d i) = 5 :=
    (count _).trans (fringe _ (EvenWheelBoundaryReading.petal_adjacent back d i))
  obtain ⟨i,ai⟩ := WheelNeighborhood.covers back d sphere.cyclic arity first
  obtain ⟨j,bj⟩ := WheelNeighborhood.covers back d sphere.cyclic arity second
  obtain ⟨k,ck⟩ := WheelNeighborhood.covers back d sphere.cyclic arity third
  change PuncturedStarReturns.rim back d i = a at ai
  change PuncturedStarReturns.rim back d j = b at bj
  change PuncturedStarReturns.rim back d k = c at ck
  have edges := FiveRimLowerThreeRim.supplied back d sphere.cyclic arity tri sphere lower five
  have ij := (edges i j).mp (by simpa only [ai,bj] using ab)
  have ik := (edges i k).mp (by simpa only [ai,ck] using ac)
  have jk := (edges j k).mp (by simpa only [bj,ck] using bc)
  let colour := cycleGraph.bicoloring_of_even 8 (by decide)
  have h1 := colour.valid ij
  have h2 := colour.valid ik
  have h3 := colour.valid jk
  cases hi : colour i <;> cases hj : colour j <;> cases hk : colour k <;> simp_all

end
end FourColor.NativeEightHubTriangleExclusion
