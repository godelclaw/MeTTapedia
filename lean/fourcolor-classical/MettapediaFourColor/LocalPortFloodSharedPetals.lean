import MettapediaFourColor.LocalPortFloodFarClusters

/-!
# Only the wings and the opposite petal can be pentagons
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Flood
open FourColor.Augment.Local.Port.Dual RimWord FourColor.Augment.Local.Port.Dual.PlanarCuts
attribute [local instance] Classical.propDecidable
variable {W : Type} {H J : SimpleGraph W} {p q : W → Ink}

open FourColor.Augment.Local.Port.Wheel
open EvenWheelBoundaryReading Fin.NatCast
open Crown (ink)
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10


open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
variable [Finite W] [H.LocallyFinite] {R : Data H}
  (geo : WheelGeometricDomain.Data R) {p x y s t v w a b m : W}


include geo in
theorem Ray.seam_play {z} (h : Ray H v s x)
    (ball : ExceptBall H v 3 x) (belt : Belt H v)
    (five : H.degree a = 5) (f : H.Adj s a) (link : HexLink H x a z) :
    ∃ r, z r = s ∧ (FlankProfile (fun i => H.degree (z i)) r ∨
      (H.degree (z (r+3)) = 5 ∧ ∀ j, H.Adj x j → H.Adj (z (r+3)) j → H.degree j = 6)) := by
  obtain ⟨r,w⟩ := link.2.2.2.1 s h.stem
  have adj := link.2.2.2.2
  have near : Near 0 r := (adj _ _).mp (by rw [w,link.1]; exact f.symm)
  have next (i j) (e : Near r i) (k : Near i j) : H.degree (z j) = 6 := by
    have si := (adj _ _).mpr e
    rw [w] at si
    exact belt.beyond _ (h.wing geo (belt.first _ h.edge.symm) (link.2.2.1 i) si)
      _ ((adj _ _).mpr k)
  have low (i) : H.degree (z i) = 5 ∨ H.degree (z i) = 6 := by
    have d : z i ≠ v := fun eq => h.far (.inr (eq ▸ link.2.2.1 i))
    have mn := geo.minimum_degree (z i)
    have mx := (ball.step (link.2.2.1 i)).low d
    omega
  have even (j) (e : ¬Near r j) (t : j ≠ r+3) : H.degree (z j) = 6 := by
    obtain ⟨i,u,l⟩ := (show ∀ r j : Index 1, ¬Near r j → j ≠ r+3 → ∃ i, Near r i ∧ Near i j by
      unfold Near; decide +kernel) r j e t
    exact next _ _ u l
  refine ⟨r,w,?_⟩
  rcases low (r+3) with m|m
  · right
    refine ⟨m, ?_⟩
    intro y xy ay
    obtain ⟨j,rfl⟩ := link.2.2.2.1 y xy
    obtain ⟨i,u,l⟩ := (show ∀ r j : Index 1, Near (r+3) j → ∃ i, Near r i ∧ Near i j by
      unfold Near; decide +kernel) r j ((adj _ _).mp ay)
    exact next _ _ u l
  left
  have start : H.degree (z 0) = 5 := by rwa [link.1]
  refine flank_profile _ r near start (next _ _ near.flip (by unfold Near; decide))
    (next _ _ near.flip (by unfold Near; decide)) (fun _ t => t.symm ▸ m) ?_ low
  intro i j e p
  have n : Near r i := Classical.byContradiction fun c => by
    have neq : i ≠ r+3 := fun l => by rw [l,m] at p; contradiction
    rw [even i c neq] at p
    contradiction
  exact next _ _ n e

end Flood

end
end FourColor.Augment.Local.Port.Height
