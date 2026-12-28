import MettapediaFourColor.StraightPolePush
import MettapediaFourColor.StraightPoleMovingCorner

/-!
# A request at a hexagon always gives a complete field
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

variable [Fintype W] (geo : WheelGeometricDomain.Data R) {v w p q r : W}

open Port.Height.Flood

attribute [local instance] Classical.propDecidable

variable {a b z t : W}

variable {c u : W}


open Port.Wheel Parallel Ternary

open GeometricWheelIndependentHats (seam)
open Port Port.Dual RimWord PhysicalKempeBoundary Moment

variable (d : G.Dart)
local notation "P" => (fun i : Index 0 => places R d i)

include geo in
theorem fit_hands {O : Layout 0 9} (plan : MultiArc.Plan held O)
    (run : ∀ i : Index 0, held i = false → G.degree (P i) = O.width i + 4) :
    ∃ k : ℕ, ∃ _nz : NeZero k, ∃ L : Layout 0 k, MultiArc.Align held O L ∧
      ∀ i : Index 0, G.degree (P i) = L.width i + 4 := by
  let u := fun i : Index 0 => G.degree (P i) - 4
  have low (i : Index 0) : 5 ≤ G.degree (P i) := geo.minimum_degree _
  have pos (i) : 0 < u i := Nat.sub_pos_of_lt (low i)
  have same (i) (hi : held i = false) : u i = O.width i := by
    unfold u
    rw [run i hi,Nat.add_sub_cancel]
  obtain ⟨k,nz,L,eq,a⟩ := plan.fit u pos same
  refine ⟨k,nz,L,a,fun i => ?_⟩
  rw [eq]
  exact (Nat.sub_add_cancel (le_trans (by decide : 4 ≤ 5) (low i))).symm

theorem six_field (disk : MultiDisks geo)
    (start : ∀ {p q}, G.Adj p q → ∃ f, Defect G p q f)
    (hit : Push G a b) (db : G.degree b = 6) : ∃ q, Vertex.Proper G q := by
  obtain ⟨e,deg,hit⟩ := push_six geo hit db
  rcases hit with ⟨run,five⟩|⟨run,five⟩
  · obtain ⟨p,hp⟩ := start (petal_adjacent R e (-(4 : Index 0)))
    obtain ⟨k,nz,L,A,prof⟩ := fit_hands geo e left_plan run
    have mid : G.degree (L.z geo e deg prof A.full (L.start 2)) = 5 := by
      rw [L.seam_eq geo e deg prof A.full]
      exact five
    obtain ⟨field,_⟩ := MultiArc.left_colour A geo e deg prof mid (disk A e deg prof) hp
    exact ⟨fun v => palette (field v),
      fun _ _ g eq => field.valid g (palette.injective eq)⟩
  obtain ⟨p,hp⟩ := start (petal_adjacent R e (-(3 : Index 0)))
  obtain ⟨k,nz,L,A,prof⟩ := fit_hands geo e right_plan run
  have mid : G.degree (L.z geo e deg prof A.full (L.start 1)) = 5 := by
    rw [L.seam_eq geo e deg prof A.full]
    exact five
  obtain ⟨field,_⟩ := MultiArc.right_colour A geo e deg prof mid (disk A e deg prof) hp
  exact ⟨fun v => palette (field v),
    fun _ _ g eq => field.valid g (palette.injective eq)⟩

end
end FourColor.Augment.Local.Straight.Surround
