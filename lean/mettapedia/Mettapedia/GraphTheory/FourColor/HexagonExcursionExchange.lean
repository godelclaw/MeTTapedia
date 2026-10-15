import Mettapedia.GraphTheory.FourColor.L0RimCoclosure

/-! # Joint connectivity at an alternating facial hexagon

Close a marked open path through the disjoint removed piece. Its three
outside excursions then define one noncrossing matching of all six hexagon
vertices. If the old local pairing and that matching are connected, the
outside matching is exactly the local pairing after flipping the alternating
hexagon. The full matching, including the closing excursion, is essential.
-/

namespace Mettapedia.GraphTheory.FourColor.HexagonExcursionExchange

open L0RimCoclosure
open GoertzelV24HexagonPairingTargetAwareBoundary

def before : Fin 6 → Fin 6 := fullMate 0
def after : Fin 6 → Fin 6 := fullMate 3

def joined (mate : Fin 6 → Fin 6) : SimpleGraph (Fin 6) where
  Adj x y := x ≠ y ∧ (before x = y ∨ before y = x ∨ mate x = y ∨ mate y = x)
  symm := ⟨by intro x y h; exact ⟨h.1.symm,by tauto⟩⟩
  loopless := ⟨by intro x h; exact h.1 rfl⟩

def rejoined (mate : Fin 6 → Fin 6) : SimpleGraph (Fin 6) where
  Adj x y := x ≠ y ∧ (after x = y ∨ after y = x ∨ mate x = y ∨ mate y = x)
  symm := ⟨by intro x y h; exact ⟨h.1.symm,by tauto⟩⟩
  loopless := ⟨by intro x h; exact h.1 rfl⟩

private instance (mate : Fin 6 → Fin 6) : DecidableRel (joined mate).Adj := by
  dsimp [joined]
  infer_instance

private instance (mate : Fin 6 → Fin 6) : DecidableRel (rejoined mate).Adj := by
  dsimp [rejoined]
  infer_instance

private theorem joined_classification : ∀ pattern : Fin 5,
    (joined (fullMate pattern)).Connected → fullMate pattern = after := by
  decide +kernel

/-- A marked path visiting all three old hexagon arcs forces the opposite
three-arc pairing, once its two free ends have been closed disjointly. -/
theorem outside_matching_forced (mate : Fin 6 → Fin 6) (planar : FullMatching mate)
    (connected : (joined mate).Connected) : mate = after := by
  obtain ⟨pattern,rfl⟩ := full_matching_exhaustive mate planar
  exact joined_classification pattern connected

/-- After the flip, each outside excursion closes against its own new local
arc. No two distinct matched pairs remain connected through the hexagon. -/
theorem flip_matches_outside (mate : Fin 6 → Fin 6) (planar : FullMatching mate)
    (connected : (joined mate).Connected) (p : Fin 6) : after p = mate p := by
  rw [outside_matching_forced mate planar connected]

private theorem rejoined_after : ∀ p q,
    (rejoined after).Reachable p q ↔ q = p ∨ q = after p := by decide +kernel

/-- Each component of the new strand graph contains exactly one matched
hexagon arc. The actual outer excursions may have arbitrary length. -/
theorem rejoined_reachable_iff (mate : Fin 6 → Fin 6) (planar : FullMatching mate)
    (connected : (joined mate).Connected) (p q : Fin 6) :
    (rejoined mate).Reachable p q ↔ q = p ∨ q = after p := by
  rw [outside_matching_forced mate planar connected]
  exact rejoined_after p q

/-- Noncrossing of only the two unmarked return arcs is weaker than the
joint hypothesis: the omitted closing arc can cross those returns. -/
theorem incomplete_outside_observation :
    IsNoncrossingMatching ![0,5,4,3,2,1] ∧
      (joined ![3,5,4,0,2,1]).Connected ∧
      ¬ IsNoncrossingMatching ![3,5,4,0,2,1] ∧
      (rejoined ![3,5,4,0,2,1]).Connected := by
  unfold IsNoncrossingMatching ChordsCross
  decide +kernel

end Mettapedia.GraphTheory.FourColor.HexagonExcursionExchange
