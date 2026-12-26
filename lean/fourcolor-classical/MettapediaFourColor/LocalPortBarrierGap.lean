import MettapediaFourColor.LocalPortBarrierPentagons

/-!
# An exterior matching from a bound on the boundary

Delete an even patch W with six or more vertices and at most eight
exits. Choose any interior set A whose neighbours are all in W.
In a putative Tutte obstruction, placing A on the far side of the
cut saves twice its boundary in the count of monochromatic darts.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Splice.Barrier
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24CubicSmallBoundaryCycle GoertzelV24FaceOrbitIncidence
open GoertzelV24TwoEdgeCutMinimality
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {K : SimpleGraph V} [DecidableRel K.Adj]
  {A B C S W : Finset V} {x y z : V} {w : Fin 6 ↪ V} (g : Geometry K)
open GoertzelV24OrbitFaceCyclicOrder
variable {D : Data K} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)

include sphere g in
theorem covered_by_gap (internal : CubicDualInternallySixConnected K)
    (evenW : Even W.card) (large : 6 ≤ W.card) (width : cost K W ≤ 8)
    (inner : Apart K A Wᶜ)
    (gap : ∀ B ⊆ Wᶜ, 3 * W.card + 2 * cost K W <
      18 + 2 * cost K A + (same K (A ∪ B)).card) :
    Covered K W := by
  have n : Fintype.card K.Dart = 3 * Fintype.card V :=
    D.toRotationSystem.card_darts_eq_three_times_card_vertices sphere.spherical.cubic
  have even : Even (Fintype.card V) := by
    have e := D.toRotationSystem.card_darts_eq_twice_card_edges
    change Fintype.card K.Dart = 2 * _ at e
    rw [Nat.even_iff]
    omega
  by_contra bad
  obtain ⟨B,off,bound⟩ := tutte_bound g internal even evenW large width bad
  have low := gap B off
  have total := same_count K (A ∪ B)
  rw [n,apart_add (inner.shrink (Finset.Subset.refl _) off)] at total
  omega

include sphere g in
theorem six_exits (internal : CubicDualInternallySixConnected K)
    (eight : W.card = 8) (width : cost K W ≤ 6)
    (inner : Apart K A Wᶜ) (four : 4 ≤ cost K A) :
    Covered K W := by
  apply covered_by_gap g sphere internal (by rw [eight]; decide) (by omega) (by omega) inner
  intro B _
  have low := surface_bound g sphere (A ∪ B) (A := ∅) (Finset.empty_subset _)
    (by simp)
  omega

include sphere g in
theorem rim_six (internal : CubicDualInternallySixConnected K)
    (size : W.card = 6) (width : cost K W ≤ 6)
    (d : K.Dart) (start : d.fst ∈ W) (stop : d.snd ∈ W)
    (face : ShortFaces.size D.toRotationSystem (dartOrbitFace D.toRotationSystem d) = 6) :
    Covered K W := by
  have empty : Apart K ∅ Wᶜ := ⟨by simp,fun _ _ h => (Finset.notMem_empty _ h).elim⟩
  apply covered_by_gap g sphere internal (by rw [size]; decide) (by omega) (by omega) empty
  intro B off
  have sameD : d ∈ same K B := mem_same.mpr ⟨fun h => (Finset.mem_compl.mp (off h) start).elim,
    fun h => (Finset.mem_compl.mp (off h) stop).elim⟩
  have low := surface_bound g sphere B (A := {d}) (Finset.singleton_subset_iff.mpr sameD)
    (by intro t h; rw [Finset.mem_singleton] at h; exact h.symm ▸ face)
  rw [Finset.card_singleton] at low
  rw [Finset.empty_union]
  omega

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Splice.Barrier
