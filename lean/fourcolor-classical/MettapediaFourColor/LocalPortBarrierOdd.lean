import MettapediaFourColor.LocalPortBarrierShrink
import MettapediaFourColor.LocalPortBarrierPentagons

/-!
# A matching through the contracted vertex

Deleting the representative costs a third extra component.
An inner cut and a lower bound on same-side darts rule this out.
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


variable {D : Data K} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)

include sphere g in
theorem shrink_matching (internal : CubicDualInternallySixConnected K)
    (odd : Odd W.card) (big : 7 ≤ W.card) (width : cost K W ≤ 11)
    (inner : Apart K A Wᶜ)
    (gap : ∀ B ⊆ Wᶜ, 3 * W.card + 2 * cost K W <
      27 + 2 * cost K A + (same K (A ∪ B)).card)
    (hx : x ∈ W) :
    ∃ M : (shrink K (W.erase x) x).Subgraph, M.IsPerfectMatching := by
  classical
  have n : Fintype.card K.Dart = 3 * Fintype.card V :=
    D.toRotationSystem.card_darts_eq_three_times_card_vertices sphere.spherical.cubic
  have even : Even (Fintype.card V) := by
    have e := D.toRotationSystem.card_darts_eq_twice_card_edges
    change Fintype.card K.Dart = 2 * _ at e
    rw [Nat.even_iff]
    omega
  have size := Finset.card_erase_of_mem hx
  have small : Even (W.erase x).card := by
    rw [Nat.even_iff]
    rw [Nat.odd_iff] at odd
    omega
  by_contra bad
  obtain ⟨S,off,I,inst,f,many,all,ne,sep⟩ :=
    obstruction (shrink K (W.erase x) x) (fun _ _ h => .inl h) even small bad
  have mem := must_delete g internal (by omega : 6 ≤ (W.erase x).card)
    (Finset.notMem_erase x W) many all ne sep
  have high : (S.erase x).card + 3 ≤ Fintype.card I := by
    rw [Finset.card_erase_of_mem mem]
    have := Finset.card_pos.mpr ⟨x,mem⟩
    omega
  have sides : W.erase x ∪ S = W ∪ S.erase x := by
    ext i
    by_cases h : i = x
    · simp [h,hx,mem]
    simp [h]
  rw [sides] at all
  obtain ⟨B,h,score⟩ := barrier_surplus (k := 3) g internal (by omega) width high all ne
    (fun i j e => (sep i j e).1)
  have low := gap B h
  have total := same_count K (A ∪ B)
  rw [n,apart_add (inner.shrink (Finset.Subset.refl _) h)] at total
  omega

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Splice.Barrier
