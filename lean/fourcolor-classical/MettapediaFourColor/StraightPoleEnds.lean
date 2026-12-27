import MettapediaFourColor.StraightPoleIncidence

/-!
# The surviving neighbours after opening the first pole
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

variable (r : Rings G d.fst w) (cov : Covered G)
  (all : ∀ a, 7 ≤ G.degree a → a = d.fst ∨ a = w) (hw : 7 ≤ G.degree w)
include r cov all hw

theorem ends (i : Index n) (y : W) (e : (Wheel.puncture G d.fst).Adj (z i) y) :
    y = w ∨ y = z (i - 1) ∨ y = z (i + 1) := by
  obtain ⟨a,b,ea,eb,ab,sa,sb⟩ := left_right geo d deg s i
  have far (u : W) (h : G.Adj d.fst u) : u ≠ w := by
    have := (r.pent u).mpr (.inl h)
    rintro rfl
    omega
  have apart (u : W) (h : G.Adj d.fst u) (j : Index n) : u ≠ z j :=
    fun eq => ((L).outermost geo d deg s (Thread.order n) j).1 (.inr (eq ▸ h))
  have pi := pole geo d deg s r cov all
  have prev : G.Adj (z i) (z (i - 1)) := by
    simpa only [sub_add_cancel] using (along geo d deg s (i-1)).symm
  have dist : z (i - 1) ≠ z (i + 1) := fun h =>
    steps i ((L).separate geo d deg s (Thread.order n) h)
  exact exhaust (pi i).2 sa sb (pi i).1.symm prev (along geo d deg s i)
    ab (far a ea) (apart a ea _) (apart a ea _) (far b eb) (apart b eb _) (apart b eb _)
    (pi _).1.ne (pi _).1.ne dist e.2.2 (fun h => e.2.1 (.inr (h.symm ▸ ea)))
    (fun h => e.2.1 (.inr (h.symm ▸ eb)))

/-- Change the seam ring and the opened wheel only. -/
theorem restore_poles {p : W → Ink} (ok : Vertex.Proper (Wheel.puncture G d.fst) p) :
    ∃ full : G.Coloring Color, ∀ a ∉ Wheel.core G d.fst, (∀ i, z i ≠ a) →
      PhysicalKempeBoundary.palette (full a) = p a := by
  obtain ⟨q,h,fill,keep⟩ := install_rim (fun i => (pole geo d deg s r cov all i).1.ne.symm)
    ((L).separate geo d deg s (Thread.order n)) ok (ends geo d deg s r cov all hw)
  obtain ⟨full,same⟩ := (L).restore geo d deg s (Thread.order n) h fill
  exact ⟨full,fun a outside off => (same _ outside).trans (keep a off)⟩

end
end FourColor.Augment.Local.Straight.Surround
