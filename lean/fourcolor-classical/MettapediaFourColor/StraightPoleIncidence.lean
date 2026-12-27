import MettapediaFourColor.StraightPoleFive

/-!
# Every exterior site sees its two petals and the opposite pole
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

open Port Port.Dual RimWord Port.Wheel
open Fin.NatCast
variable {n : ℕ}

variable [Finite W] (geo : WheelGeometricDomain.Data R) (d : G.Dart)
  (deg : G.degree d.fst = n + 5)
  (s : ∀ i : Index n, G.degree (petal R d (-i)) = 5)
  {w : W}
local notation "L" => (Thread.shell n)
local notation "z" => Layout.z (Thread.shell n) geo d deg s (Thread.order n)

theorem left_right (i : Index n) :
    ∃ a b, G.Adj d.fst a ∧ G.Adj d.fst b ∧ a ≠ b ∧
      G.Adj (z i) a ∧ G.Adj (z i) b := by
  refine ⟨petal R d (-i),petal R d (-i+1),petal_adjacent R d _,petal_adjacent R d _,?_,?_⟩
  · intro h
    have e := petal_injective R d geo.cyclic deg h
    have bad : (0 : Index n) = 1 := add_left_cancel ((add_zero (-i)).trans e)
    exact zero_ne_one bad
  have eq : z i = GeometricWheelIndependentHats.seam R geo d deg (-i) :=
    (L).seam_eq geo d deg s (Thread.order n) i
  rw [eq]
  exact ⟨((GeometricWheelIndependentHats.petal_seam_iff R geo d deg _ _).mpr (.inl rfl)).symm,
    ((GeometricWheelIndependentHats.petal_seam_iff R geo d deg _ _).mpr (.inr rfl)).symm⟩

theorem along (i : Index n) : G.Adj (z i) (z (i+1)) := by
  obtain ⟨j,h⟩ := (L).forward geo d deg s (Thread.order n) i
  exact (Corner.rotate R geo.triangular h).1.symm

theorem pole (r : Rings G d.fst w) (cov : Covered G)
    (all : ∀ a, 7 ≤ G.degree a → a = d.fst ∨ a = w) (i : Index n) :
    G.Adj w (z i) ∧ G.degree (z i) = 5 := by
  obtain ⟨away,u,e,f⟩ := (L).outermost geo d deg s (Thread.order n) i
  exact r.outside cov all (not_or.mp away).1 (not_or.mp away).2 e f

end
end FourColor.Augment.Local.Straight.Surround
