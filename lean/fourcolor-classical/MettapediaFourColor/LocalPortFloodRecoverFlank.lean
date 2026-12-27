import MettapediaFourColor.LocalPortFloodRayAcross

/-!
# Recovering a flank from an actual seam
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


omit [Finite W] in
include geo in
theorem Ray.flank {z} (h : Ray H v s x) (hi : 7 ≤ H.degree v)
    (ball : ExceptBall H v 3 x) (sep : Unpaired H)
    (iso : ∀ i, H.degree i = 5 → Isolated H i) (five : H.degree a = 5)
    (e : H.Adj x a) (f : H.Adj s a)
    (link : HexLink H x a z) :
    ∃ r, z r = s ∧ FlankProfile (fun i => H.degree (z i)) r := by
  obtain ⟨r,w⟩ := link.2.2.2.1 s h.stem
  have adj := link.2.2.2.2
  have near : Near 0 r := (adj _ _).mp (by rw [w,link.1]; exact f.symm)
  have low (i) : H.degree (z i) = 5 ∨ H.degree (z i) = 6 := by
    have d : z i ≠ v := fun eq => h.far (.inr (eq ▸ link.2.2.1 i))
    have mn := geo.minimum_degree (z i)
    have mx := (ball.step (link.2.2.1 i)).low d
    omega
  have start : H.degree (z 0) = 5 := by rwa [link.1]
  have apart (i j) (n : Near i j) (m : H.degree (z i) = 5) : H.degree (z j) = 6 :=
    (iso (z i) m).2 _ ((adj _ _).mpr n)
  refine ⟨r,w,flank_profile _ r near start (apart 0 1 (by unfold Near; decide) start)
    (apart 0 5 (by unfold Near; decide) start) ?_ apart low⟩
  rintro _ rfl
  apply (low (r + 3)).resolve_left
  intro m
  have u := ray_across geo link r
  rw [w] at u
  exact sep _ _ hi ⟨x,_,a,h,u,m,five,e,f⟩

omit [Finite W] in
theorem short_path (five : H.degree p = 5) (close : ¬SmallBall H 2 p) :
    ∃ v, 7 ≤ H.degree v ∧ CloseTwo H v p := by
  by_contra! h
  apply close
  refine ⟨by omega,fun i e => ⟨?_,fun j f => ?_⟩⟩
  · exact Nat.le_of_not_gt fun t => h i t (.inl (.inr e))
  exact Nat.le_of_not_gt fun t => h j t (.inr ⟨_,e,f⟩)

end Flood

end
end FourColor.Augment.Local.Port.Height
