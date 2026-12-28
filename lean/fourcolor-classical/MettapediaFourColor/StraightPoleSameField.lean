import MettapediaFourColor.StraightPoleSameWings
import MettapediaFourColor.StraightPoleFlanked

/-!
# One specified conflict suffices on the same side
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

theorem same_field (disk : ArcDisks geo)
    (start : ∀ {p q}, G.Adj p q → ∃ f, Defect G p q f)
    (hit : SameWings G) : ∃ q, Vertex.Proper G q := by
  obtain ⟨d,num,run,five⟩ := face_wings geo hit
  obtain ⟨p,hp⟩ := start (petal_adjacent R d (-Arc.last 0))
  let u := fun i : Index 0 => G.degree (petal R d (-i)) - 4
  have low (i : Index 0) : 5 ≤ G.degree (petal R d (-i)) := geo.minimum_degree _
  have pos (i) : 0 < u i := Nat.sub_pos_of_lt (low i)
  have same (i) (hi : i ≠ Arc.last 0) : u i = runFive.width i := by
    change G.degree (places R d i) - 4 = _
    rw [run i hi,Nat.add_sub_cancel]
  obtain ⟨k,nz,L,eq,a⟩ := Arc.fit runFive runFive_span u pos same
  have prof (i : Index 0) : G.degree (petal R d (-i)) = L.width i + 4 := by
    rw [eq]
    exact (Nat.sub_add_cancel (le_trans (by decide : 4 ≤ 5) (low i))).symm
  have mid : G.degree (L.z geo d num prof a.order (L.start 2)) = 5 := by
    rw [L.seam_eq geo d num prof a.order]
    exact five
  obtain ⟨q,hq,field,_⟩ := Arc.middle_colour a geo d num prof mid
    (disk d num runFive (by decide) a prof) hp
  exact ⟨fun v => palette (field v),
    fun _ _ e eq => field.valid e (palette.injective eq)⟩

end
end FourColor.Augment.Local.Straight.Surround
