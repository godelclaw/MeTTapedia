import MettapediaFourColor.LocalPortFloodAxialWheel

/-!
# Reading the two pentagons as one boundary problem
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
variable [H.LocallyFinite] {R : Data H}
  (geo : WheelGeometricDomain.Data R) {p x y s t v w a b m : W}

def AxialProfile (a : Index 1 → ℕ) :=
  ∃ k : ℕ, ∃ _ : NeZero k, ∃ L : Layout 1 k, ∃ A, L.Ordered ∧
    AxialTest L A ∧ L.Strategy A ∧ ∀ i, a i = L.width i + 4

theorem axial_profile (a : Index 1 → ℕ)
    (start : a 0 = 5) (right : a 1 = 6) (left : a 5 = 6)
    (mid : a 3 = 6) (side : a 2 = 5 ∨ a 4 = 5)
    (low : ∀ i, a i = 5 ∨ a i = 6) : AxialProfile a := by
  rcases low 2 with l|l <;> rcases low 4 with r|r
  · refine ⟨9,inferInstance,rim565656,_,order565656,axis565656,axialPlay565656,?_⟩
    intro i
    fin_cases i <;> assumption
  · refine ⟨10,inferInstance,rim565666,_,order565666,axis565666,axialPlay565666,?_⟩
    intro i
    fin_cases i <;> assumption
  · refine ⟨10,inferInstance,rim566656,_,order566656,axis566656,axialPlay566656,?_⟩
    intro i
    fin_cases i <;> assumption
  omega

include geo in
theorem Ray.profile_at {z} (h : Ray H v s x) (t : Ray H s x p)
    (b : Belt H v) (ball : ExceptBall H v 3 x) (size : H.degree p = 5)
    (side : ∀ i, H.Adj x i → H.Adj p i → H.degree i = 6)
    (five : H.degree a = 5) (e : H.Adj x a) (f : H.Adj s a)
    (link : HexLink H x p z) : AxialProfile (fun i => H.degree (z i)) := by
  have far (i) : z i ≠ v := fun eq => h.far (.inr (eq ▸ link.2.2.1 i))
  refine axial_profile _ (link.1.symm ▸ size) ?_ ?_ ?_ ?_ ?_
  · apply side _ (link.2.2.1 _)
    rw [← link.1]
    exact (link.2.2.2.2 _ _).mpr (by unfold Near; decide)
  · apply side _ (link.2.2.1 _)
    rw [← link.1]
    exact (link.2.2.2.2 _ _).mpr (by unfold Near; decide)
  · rw [← t.reverse.opposite link]
    exact b.first s h.edge.symm
  · rcases Ray.side t e f link with u|u
    · left; rwa [← u]
    right; rwa [← u]
  intro i
  have mn : 5 ≤ H.degree (z i) := geo.minimum_degree _
  have mx := (ball.step (link.2.2.1 i)).low (far i)
  omega

include geo in
theorem Ray.profile {z} (h : Ray H v s x) (t : Ray H s x p)
    (b : Belt H v) (ball : ExceptBall H v 3 x) (iso : Isolated H p)
    (five : H.degree a = 5) (e : H.Adj x a) (f : H.Adj s a)
    (link : HexLink H x p z) : AxialProfile (fun i => H.degree (z i)) :=
  Ray.profile_at geo h t b ball iso.1 (fun i _ => iso.2 i) five e f link

end Flood

end
end FourColor.Augment.Local.Port.Height
