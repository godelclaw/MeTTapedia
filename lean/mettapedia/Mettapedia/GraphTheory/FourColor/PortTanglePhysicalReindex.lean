import Mettapedia.GraphTheory.FourColor.L0JunctionPlacement

/-! # Actual physical mates under a port-coordinate change

The same complete colouring and connected component are retained. The
mate changes by conjugation; no endpoint matching is chosen independently.
-/
namespace Mettapedia.GraphTheory.FourColor.PortTangleKempeRestriction

open GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle
open GoertzelV24PortTangleCommonKempeWeb GoertzelV24PortTangleCutParity
open GoertzelV24PortTanglePhysicalKempeClosure
open GoertzelV24HexagonPairingTargetAwareBoundary

noncomputable section
set_option autoImplicit false
universe u
variable {V I P Q : Type u}
  [Fintype V] [Fintype I] [Fintype P] [Fintype Q]
  [DecidableEq V] [DecidableEq I] [DecidableEq P] [DecidableEq Q]
  (T : PortTangle V I P) (ports : Q ≃ P) (cubic : IsCubic T)
  (c : Coloring (reindexed T ports)) (proper : IsProper c) (pair : TaitColorPair)

theorem mate_unindex (q : Q) :
    physicalMate T cubic (unindex T ports c)
      (L0JunctionPlacement.proper_unindex T ports c proper) pair (ports q) =
    ports (physicalMate (reindexed T ports)
      (L0JunctionPlacement.cubic_reindexed T ports cubic) c proper pair q) := by
  let cubicQ := L0JunctionPlacement.cubic_reindexed T ports cubic
  have active_read (p : Q) :
      pairActiveDart (unindex T ports c) pair (.inr (ports p)) ↔
        pairActiveDart c pair (.inr p) := by
    simp [pairActiveDart,unindex]
  by_cases active : pairActiveDart c pair (.inr q)
  · let m := physicalMate (reindexed T ports) cubicQ c proper pair q
    have spec := (physicalMate_eq_iff_of_active
      (reindexed T ports) cubicQ c proper pair q m active).mp rfl
    apply (physicalMate_eq_iff_of_active T cubic _ _ pair (ports q) (ports m)
      ((active_read q).mpr active)).mpr
    refine ⟨ports.injective.ne spec.1,(active_read m).mpr spec.2.1,?_⟩
    exact L0JunctionPlacement.connected_unindex T ports c pair spec.2.2
  · have inactive : ¬ pairActiveDart (unindex T ports c) pair (.inr (ports q)) := by
      simpa only [active_read] using active
    rw [physicalMate_eq_self_of_inactive T cubic _ _ pair (ports q) inactive,
      physicalMate_eq_self_of_inactive (reindexed T ports) cubicQ c proper pair q active]

end
end Mettapedia.GraphTheory.FourColor.PortTangleKempeRestriction
