import MettapediaFourColor.FifteenPortPentagons
import MettapediaFourColor.ExactFiveTerminalPeeling

/-!
# An unfilled original five-cycle supplies an actual pentacap

The last genuine peel has fifteen dual vertices and ten boundary edges.
Its six inner faces are pentagons. Exact original face transport turns
its terminal star into a source degree-five vertex with five degree-five
neighbours. No cylinder coordinates or colouring are assumed.

This reconstructs the pentacap mechanism in Kutnar--Marušič,
*On cyclic edge-connectivity of fullerenes*, Theorem 2.4
(arXiv:math/0702511), using literal native shores and face transport.
-/
namespace FourColor.ExactFiveTerminalPeeling

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open L0NativeMinimumPerimeter NativeTriangularDual

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] (rotation : Data G)
  (sphere : SphericalSixStarSupply.Sphere G rotation)
  (degrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6)

local notation "H" => graph rotation sphere
local notation "D" => data rotation sphere (NativeFiveSixDual.low degrees)
local instance dualAdjLastPeel : DecidableRel (H).Adj := Classical.decRel _

theorem Chain.last_peel {cut last : ExactSizedCyclicEdgeCut H 5} {n : ℕ}
    (chain : Chain rotation sphere degrees cut last n) (positive : 0 < n) :
    ∃ before : ExactSizedCyclicEdgeCut H 5,
      ∃ boundary : BoundaryCycle D {f | before.side f},
        boundary.walk.length = 10 ∧
        last.side = PlanePatchInwardCut.interiorSide D _ boundary := by
  induction chain with
  | stop => omega
  | @peel cut next last n boundary ten inside tail induction =>
    by_cases zero : n = 0
    · subst n
      have same : next = last := by cases tail; rfl
      subst last
      exact ⟨cut,boundary,ten,inside⟩
    · exact induction (by omega)

end
end FourColor.ExactFiveTerminalPeeling

namespace FourColor.NativePentacapSupply

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24RotationSystemPrimalGraphBacking
open L0NativeMinimumPerimeter NativeTriangularDual

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] (rotation : Data G)
  (sphere : SphericalSixStarSupply.Sphere G rotation)
  (degrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6)

local notation "R" => rotation.toRotationSystem
local notation "N" => native rotation sphere
local notation "H" => graph rotation sphere
local notation "D" => data rotation sphere (NativeFiveSixDual.low degrees)
local notation "P" => primalDartEquiv N (simple rotation sphere (NativeFiveSixDual.low degrees))
local instance dualAdj : DecidableRel (H).Adj := Classical.decRel _

include sphere degrees in
theorem at_last_peel (before last : ExactSizedCyclicEdgeCut H 5)
    (boundary : BoundaryCycle D {f | before.side f})
    (ten : boundary.walk.length = 10)
    (inside : last.side = PlanePatchInwardCut.interiorSide D _ boundary)
    (terminal : Nat.card {f // last.side f} = 5) :
    ∃ v : V, G.degree v = 5 ∧ ∀ w, G.Adj v w → G.degree w = 5 := by
  have count := ExactFivePeeling.interior_count rotation sphere degrees before boundary
  rw [← inside,ten,terminal] at count
  have fifteen : Nat.card {f // before.side f} = 15 := count.symm
  obtain ⟨v,five,all,_⟩ :=
    NativeFiveShoreFilling.five_shore_vertex rotation sphere degrees last terminal
  refine ⟨v,five,?_⟩
  intro w adjacent
  let d : G.Dart := ⟨(w,v),adjacent.symm⟩
  have source : ((R).phi d).fst = v := (R).vert_phi_eq_vert_alpha d
  have onStar := all ((R).phi d) source
  rw [dartOrbitFace_phi_eq,inside] at onStar
  have original := NativeFifteenPentagons.original_face rotation sphere degrees before boundary
    fifteen ten (P d) onStar
  rw [graph_face_period] at original
  exact original

include sphere degrees in
theorem from_unfilled (C : cycleGraph 5 ↪g G)
    (unfilled : ¬ ∃ v : V, G.degree v = 5 ∧ ∀ i, G.Adj v (C i)) :
    ∃ v : V, G.degree v = 5 ∧ ∀ w, G.Adj v w → G.degree w = 5 := by
  obtain ⟨cut,_,leftSize,rightSize,_,_⟩ :=
    NativeFiveShoreFilling.unfilled_large_shores rotation sphere degrees C unfilled
  obtain ⟨last,n,chain,terminal,measure⟩ :=
    ExactFiveTerminalPeeling.reaches_five rotation sphere degrees cut (by omega)
  have positive : 0 < n := by omega
  obtain ⟨before,boundary,ten,inside⟩ :=
    ExactFiveTerminalPeeling.Chain.last_peel rotation sphere degrees chain positive
  exact at_last_peel rotation sphere degrees before last boundary ten inside terminal

end
end FourColor.NativePentacapSupply
