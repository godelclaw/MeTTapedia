import Mettapedia.GraphTheory.FourColor.GoertzelV24PortTanglePrimalKempeGraph
import Mettapedia.GraphTheory.FourColor.GoertzelV24PortTanglePhysicalKempeClosure
import Mettapedia.GraphTheory.FourColor.BoundarySmallCutViability

/-! # Actual port-tangle circuits as multigraph components

The edge carrier consists of active interior darts. The two orientations
of an interior edge are retained; duplicating an edge does not change
reachability. Every quotient component is an actual physical component,
including components that meet no boundary port.
-/

namespace Mettapedia.GraphTheory.FourColor.PortTangleCircuitMultigraph

open SimpleGraph GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle
open GoertzelV24PortTangleCommonKempeWeb GoertzelV24PortTangleKempeEndpoints
open GoertzelV24PortTanglePrimalKempeGraph GoertzelV24PortTanglePhysicalKempeClosure
open GoertzelV24HexagonPairingTargetAwareBoundary GoertzelV24PortTangleCutParity
open GoertzelV24BoundaryEssentialGluing GoertzelV24BoundaryEssentialGluing.Multigraph

noncomputable section
attribute [local instance] Classical.propDecidable

variable {V I P : Type} [Fintype V] [Fintype I] [Fintype P]
  [DecidableEq V] [DecidableEq I] [DecidableEq P]
  (T : PortTangle V I P) (c : Coloring T) (pair : TaitColorPair)

def circuit : Multigraph V {d : I // pairActiveDart c pair (.inl d)} where
  fst d := T.vert (.inl d.val)
  snd d := T.vert (.inl (T.alpha d.val))

omit [Fintype V] [Fintype I] [Fintype P] [DecidableEq V] [DecidableEq I] [DecidableEq P] in
theorem step_iff (u v : V) :
    (circuit T c pair).Step u v ↔ (primalKempeGraph T c pair).Adj u v := by
  constructor
  · rintro ⟨⟨d,active⟩,_,ends⟩
    exact ⟨d,active,ends⟩
  · rintro ⟨d,active,ends⟩
    exact ⟨⟨d,active⟩,not_false,ends⟩

theorem reach_iff (u v : V) :
    (circuit T c pair).Reach u v ↔ (primalKempeGraph T c pair).Reachable u v := by
  rw [reachable_iff_reflTransGen]
  have same : (circuit T c pair).Step = (primalKempeGraph T c pair).Adj :=
    funext fun x => funext fun y => propext (step_iff T c pair x y)
  change Relation.ReflTransGen (circuit T c pair).Step u v ↔ _
  rw [same]

theorem dart_reach_iff {d e : I ⊕ P}
    (hd : pairActiveDart c pair d) (he : pairActiveDart c pair e) :
    (circuit T c pair).Reach (T.vert d) (T.vert e) ↔ KempeConnected T c pair d e := by
  rw [reach_iff]
  exact (kempeConnected_iff_primal_reachable T c pair hd he).symm

/-- This predicate quantifies over all physical components, including
closed components, without selecting a favourable boundary reading. -/
def AllMeetBoundary : Prop :=
  ∀ d, pairActiveDart c pair d → ∃ p,
    pairActiveDart c pair (.inr p) ∧ KempeConnected T c pair d (.inr p)

theorem visible_of_allMeetBoundary (cubic : IsCubic T) (proper : IsProper c)
    (allMeet : AllMeetBoundary T c pair) (v : V) :
    ∃ p, pairActiveDart c pair (.inr p) ∧
      (circuit T c pair).Reach v (T.vert (.inr p)) := by
  obtain ⟨d,hd⟩ := Finset.card_pos.mp (show 0 < (activeDartsAt T c pair v).card by
    rw [card_activeDartsAt_eq_two T cubic c proper pair v]
    decide)
  obtain ⟨based,active⟩ := (mem_activeDartsAt_iff T c pair v d).mp hd
  obtain ⟨p,hp,connected⟩ := allMeet d active
  refine ⟨p,hp,?_⟩
  rw [← based]
  exact (dart_reach_iff T c pair active hp).mpr connected

/-- The mate observation determines exactly the port reachability of
the actual multigraph. Inactive ports must be excluded explicitly. -/
theorem port_reach_iff (cubic : IsCubic T) (proper : IsProper c)
    (p q : P) (hp : pairActiveDart c pair (.inr p))
    (hq : pairActiveDart c pair (.inr q)) :
    (circuit T c pair).Reach (T.vert (.inr p)) (T.vert (.inr q)) ↔
      q = p ∨ q = physicalMate T cubic c proper pair p := by
  rw [dart_reach_iff T c pair hp hq]
  constructor
  · intro connected
    by_cases same : q = p
    · exact .inl same
    · exact .inr ((physicalMate_eq_iff_of_active T cubic c proper pair p q hp).mpr
        ⟨same,hq,connected⟩).symm
  · rintro (rfl | mate)
    · exact .refl _
    · exact ((physicalMate_eq_iff_of_active T cubic c proper pair p q hp).mp mate.symm).2.2

end
end Mettapedia.GraphTheory.FourColor.PortTangleCircuitMultigraph
