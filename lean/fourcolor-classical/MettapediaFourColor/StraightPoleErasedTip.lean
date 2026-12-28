import MettapediaFourColor.LocalPortArcAwayColour
import MettapediaFourColor.LocalPortMultiArcAwayLeft
import MettapediaFourColor.LocalPortMultiArcAwayRight
import MettapediaFourColor.StraightPoleWingGain

/-!
# Both wing repairs from ordinary erasure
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

omit [Fintype W] in
theorem erased_tip (erase : EraseLow G) (d : G.Dart) (num : G.degree d.fst = 0 + 5)
    (high : G.degree (places R d (1 : Index 0)) = 7) :
    ∃ p, Vertex.Proper (Moment.erase G (· = d.fst)) p := by
  obtain ⟨p,hp⟩ := erase high.ge (petal_adjacent R d _).symm (by omega)
  exact ⟨p,fun _ _ y => hp y.2.2 y.1 y.2.1⟩

theorem same_erased (disk : ArcDisks geo)
    (erase : EraseLow G)
    (hit : SameWings G) : ∃ q, Vertex.Proper G q := by
  obtain ⟨d,num,run,five⟩ := face_wings geo hit
  obtain ⟨p,hp⟩ := erased_tip erase d num (run 1 (by decide))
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
  obtain ⟨q,hq,field,_⟩ := Arc.off_colour a geo d num prof mid
    (disk d num runFive (by decide) a prof) hp
  exact ⟨fun v => palette (field v),
    fun _ _ e eq => field.valid e (palette.injective eq)⟩


theorem six_erased (disk : MultiDisks geo)
    (erase : EraseLow G)
    (hit : Push G a b) (db : G.degree b = 6) : ∃ q, Vertex.Proper G q := by
  obtain ⟨e,deg,hit⟩ := push_six geo hit db
  rcases hit with ⟨run,five⟩|⟨run,five⟩
  · obtain ⟨p,hp⟩ := erased_tip erase e deg (run 1 rfl)
    obtain ⟨k,nz,L,A,prof⟩ := fit_hands geo e left_plan run
    have mid : G.degree (L.z geo e deg prof A.full (L.start 2)) = 5 := by
      rw [L.seam_eq geo e deg prof A.full]
      exact five
    obtain ⟨field,_⟩ := MultiArc.left_off_colour A geo e deg prof mid (disk A e deg prof) hp
    exact ⟨fun v => palette (field v),
      fun _ _ g eq => field.valid g (palette.injective eq)⟩
  obtain ⟨p,hp⟩ := erased_tip erase e deg (run 1 rfl)
  obtain ⟨k,nz,L,A,prof⟩ := fit_hands geo e right_plan run
  have mid : G.degree (L.z geo e deg prof A.full (L.start 1)) = 5 := by
    rw [L.seam_eq geo e deg prof A.full]
    exact five
  obtain ⟨field,_⟩ := MultiArc.right_off_colour A geo e deg prof mid (disk A e deg prof) hp
  exact ⟨fun v => palette (field v),
    fun _ _ g eq => field.valid g (palette.injective eq)⟩


end
end FourColor.Augment.Local.Straight.Surround
