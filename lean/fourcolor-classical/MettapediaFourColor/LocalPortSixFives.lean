import MettapediaFourColor.LocalPortSixDouble
import MettapediaFourColor.LocalPortMomentNative

/-!
# Consecutive pentagons force all three opposite pairs at the six

Use the counting identities on the physical dual. The only starting
input to the signs of the two opposite counts is a single defect on
each spoke. No particular exterior colouring is specified.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Native.Sharp
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open MinimalExceptionalEmbedding (graph rotation)
open FourColor.Augment.Local.Port.Wheel.Native ExceptionalCoreOrientation

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

local instance sharpNeighbours {W : Type*} [Finite W] (H : SimpleGraph W) (v : W) :
    Fintype (H.neighborSet v) := Fintype.ofFinite _

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (D : Data G) (sm : GraphBackedVertexMinimalTaitCounterexample D)
  {k : ℕ} [NeZero k] {z : Fin k → Face D} {x y h : Face D}

open GoertzelV24OrbitFaceCyclicOrder GoertzelV24BridgelessFaceTwoSided
open GoertzelV24TwoDefectParity
open RimWord
local instance momentFaces : Fintype (OrbitFace D.toRotationSystem) := Fintype.ofFinite _
local instance momentEq : DecidableEq (OrbitFace D.toRotationSystem) := Classical.typeDecidableEq _


variable {r : Fin 6 → Face D} (row : RimAt (rotation D sm) h r)

def exterior (h : Face D) :=
  slice (erase (graph D sm) (· = h)) (fun _ => True)

theorem swap (u v : Face D) : mass (graph D sm) u v = mass (graph D sm) v u := by
  simpa only [count_all] using symmetric (fun _ => True) (graph D sm) u v

include row

theorem read (i : Fin 6) :
    openings (exterior D sm h) r i = 4 * mass (graph D sm) h (r i) := by
  simpa only [count_all,exterior] using row.opening_count (.all _) i

theorem laws (a : (graph D sm).degree (r 0) = 5) (b : (graph D sm).degree (r 1) = 5) :
    let m := openings (exterior D sm h) r
    m 0 = m 1 ∧ m 2 + m 5 = 3 * m 0 ∧ 0 < m 3 ∧ 0 < m 4 := by
  have e := row.edge (geometry D sm).triangular 0
  change (graph D sm).Adj (r 0) (r 1) at e
  have l := constant D sm a (row.spoke 0).symm e
  have t := constant D sm b (row.spoke 1).symm e.symm
  rw [swap D sm _ h] at l
  rw [swap D sm _ h,swap D sm (r 1) (r 0)] at t
  have f := flanks D sm row a b
  have three := pos D sm (row.spoke 3)
  have four := pos D sm (row.spoke 4)
  dsimp only
  simp only [read D sm row]
  omega

theorem inputs (a : (graph D sm).degree (r 0) = 5) (b : (graph D sm).degree (r 1) = 5) :
    let S := exterior D sm h
    Six.frequency S r 2 = 0 ∧ Six.frequency S r 5 = 0 ∧
    (∀ i, ∃ p ∈ S, Six.PairAt (p ∘ r) i (i + 3)) ∧
    ∀ k : Fin 3, k ≠ 1 → ∀ i j, ∃ p ∈ S, Six.PairAt (p ∘ r) (Six.left k i) (Six.right k j) := by
  obtain ⟨eq,f,t,u⟩ := laws D sm row a b
  have cl : Closed (erase (graph D sm) (· = h)) (exterior D sm h) := (Stable.all _).closed
  have disk := rim_disk D sm row (by decide)
  have rim (p) (hp : p ∈ exterior D sm h) : Proper (p ∘ r) :=
    fun i => cl.good p hp ⟨(row.spoke i).symm.ne,(row.spoke _).symm.ne,
      row.edge (geometry D sm).triangular i⟩
  have all (p) (hp : p ∈ exterior D sm h) : Full (p ∘ r) :=
    row.full (.all _) (fun q _ => impossible D sm q) trivial (cl.good p hp)
  obtain ⟨x,y,cells⟩ := Six.two_rectangles disk cl rim all eq f t u
  exact ⟨x,y,Six.supports disk cl rim all eq f t u,cells⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Native.Sharp
