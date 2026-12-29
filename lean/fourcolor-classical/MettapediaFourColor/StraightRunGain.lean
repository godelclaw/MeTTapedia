import MettapediaFourColor.StraightBranchReadBroad
import MettapediaFourColor.StraightRunField
import MettapediaFourColor.StraightBasinGain

/-!
# Colouring from a connected region of fives

A connected component of fives can have up to five fives elsewhere.
Only its immediate outside is inspected for the degree bound. The
outside may contain arbitrarily many high vertices.
-/
namespace FourColor.Augment.Local.Straight
namespace Sphere
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

open SimpleGraphDartRotation ExceptionalCoreOrientation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24FaceDualConnectedness GoertzelV24BridgelessFaceTwoSided
open Port Port.Dual Port.Dual.Moment Port.Height.Flood

attribute [local instance] Classical.propDecidable perimeterNeighbours
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (D : Data G) (sph : BridgelessSphericalCubicMapData D.toRotationSystem)
  (g : Geometry G)

local notation "H" => (dual D sph)

open Surround Port.Wheel Surround.EndCount
open BareRim Pentads
open Pentads.Curvature Port.Wheel.Parallel Port.Wheel.Parallel.Junction
open Surround.Hinge.Branch.Wide

variable (six : CubicDualInternallySixConnected G)
include g six

local notation "B" => (Port.Height.Flood.turn D sph (unique_edges D sph g (And.left six)))

theorem run_field {x} {d : ℕ} [NeZero d] (deg : (H).degree x = d)
    {r : Fin d → Face D} (o : RimAt B x r) (lo : 6 ≤ d) (hi : d ≤ 11)
    (five : ∀ i, i.val + 3 < d → (H).degree (r i) = 5)
    {p} (ok : Vertex.Proper (Moment.erase H (· = x)) p) :
    ∃ q, Vertex.Proper H q := by
  let shared := unique_edges D sph g six.1
  let a := geometry D sph shared g six
  rcases (show d ≤ 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 by omega) with
    small|rfl|rfl|rfl|rfl
  · exact opening_row a (multi_disks D sph shared g a) deg o lo small five ok
  · obtain ⟨z,h,t⟩ := readFiveRun a deg o
      (five 0 (by change 0 + 3 < 8; decide)) (five 1 (by change 1 + 3 < 8; decide))
      (five 2 (by change 2 + 3 < 8; decide)) (five 3 (by change 3 + 3 < 8; decide))
      (five 4 (by change 4 + 3 < 8; decide))
    have disk := plate_divides D sph shared g a h FiveRun.room FiveRun.connected
    exact opening_chart a FiveRun.room h disk _ t FiveRun.cover FiveRun.reach ok
  · obtain ⟨z,h,t⟩ := readSixRun a deg o
      (five 0 (by change 0 + 3 < 9; decide)) (five 1 (by change 1 + 3 < 9; decide))
      (five 2 (by change 2 + 3 < 9; decide)) (five 3 (by change 3 + 3 < 9; decide))
      (five 4 (by change 4 + 3 < 9; decide)) (five 5 (by change 5 + 3 < 9; decide))
    have disk := plate_divides D sph shared g a h SixRun.room SixRun.connected
    exact opening_chart a SixRun.room h disk _ t SixRun.cover SixRun.reach ok
  · obtain ⟨z,h,t⟩ := readSevenRun a deg o
      (five 0 (by change 0 + 3 < 10; decide)) (five 1 (by change 1 + 3 < 10; decide))
      (five 2 (by change 2 + 3 < 10; decide)) (five 3 (by change 3 + 3 < 10; decide))
      (five 4 (by change 4 + 3 < 10; decide)) (five 5 (by change 5 + 3 < 10; decide))
      (five 6 (by change 6 + 3 < 10; decide))
    have disk := plate_divides D sph shared g a h SevenRun.room SevenRun.connected
    exact opening_chart a SevenRun.room h disk _ t SevenRun.cover SevenRun.reach ok
  obtain ⟨z,h,t⟩ := readEightRun a deg o
    (five 0 (by change 0 + 3 < 11; decide)) (five 1 (by change 1 + 3 < 11; decide))
    (five 2 (by change 2 + 3 < 11; decide)) (five 3 (by change 3 + 3 < 11; decide))
    (five 4 (by change 4 + 3 < 11; decide)) (five 5 (by change 5 + 3 < 11; decide))
    (five 6 (by change 6 + 3 < 11; decide)) (five 7 (by change 7 + 3 < 11; decide))
  have disk := plate_divides D sph shared g a h EightRun.room EightRun.connected
  exact opening_chart a EightRun.room h disk _ t EightRun.cover EightRun.reach ok

theorem run_or_tall {s : Finset (Face D)}
    (k : Curvature.Together H s) (n : s.Nonempty) (o : s ≠ Finset.univ) (sub : s ⊆ Fives H)
    (few : (Curvature.remote H s).card < 6)
    (closed : ∀ x ∉ s, ∀ y ∈ s, (H).Adj x y → 6 ≤ (H).degree x) :
    TaitColorable G ∨
      ∃ x ∉ s, ∃ d : ℕ, (H).degree x = d ∧ 12 ≤ d ∧
        ∃ _ : NeZero d, ∃ r : Fin d → Face D, RimAt B x r ∧
          (∀ i, i.val + 3 < d → r i ∈ s) ∧
            ∃ p, Vertex.Proper (Moment.erase H (· = x)) p := by
  let a := geometry D sph (unique_edges D sph g six.1) g six
  obtain ⟨x,out,d,deg,ne,r,row,first⟩ := Curvature.fan a
    (Port.Height.Flood.connected D sph).preconnected (dual_euler D sph g six) k n o few
  have min := a.minimum_degree x
  have mem := first 0 (by rw [Fin.val_zero]; omega)
  have edge := row.spoke 0
  have count : 6 ≤ d := deg ▸ closed x out _ mem edge
  obtain ⟨p,ok⟩ := basin_remove D sph g six (near_ready B k sub few mem edge)
  by_cases hi : d ≤ 11
  · left
    have five (i : Fin d) (h : i.val + 3 < d) :
        (H).degree (r i) = 5 := (Finset.mem_filter.mp (sub (first i h))).2
    obtain ⟨q,proper⟩ := run_field D sph g six deg row count hi five ok
    exact Chamber.colour (D := D) (q := q) sph g
      (fun l => proper (show (H).Adj (left D l) (outer D l) from ⟨l,rfl,rfl⟩))
  exact .inr ⟨x,out,d,deg,by omega,ne,r,row,first,p,ok⟩

theorem run_colour {s : Finset (Face D)}
    (linked : ((H).induce (s : Set _)).Preconnected) (n : s.Nonempty)
    (sub : s ⊆ Fives H) (few : (Fives H \ s).card < 6)
    (outside : ∀ x ∉ s, ∀ y ∈ s, (H).Adj x y → 6 ≤ (H).degree x ∧ (H).degree x ≤ 11) :
    TaitColorable G := by
  by_cases e : s = Finset.univ
  · have all (x) : (H).degree x = 5 :=
      (Finset.mem_filter.mp (sub (show x ∈ s by simp [e]))).2
    have eq : Fives H = s := by
      rw [e]
      exact Finset.eq_univ_of_forall (fun i => Finset.mem_filter.mpr ⟨Finset.mem_univ _,all i⟩)
    refine fives_suffice D sph g six (eq.symm ▸ linked) ?_
    rintro x _ ⟨y,_,big⟩
    have := all y
    omega
  have f : (Curvature.remote H s).card < 6 := by
    refine lt_of_le_of_lt (Finset.card_le_card ?_) few
    intro x h
    obtain ⟨a,u,v,_⟩ := Finset.mem_filter.mp h
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨a,v⟩,u⟩
  rcases run_or_tall D sph g six (together_of_induce linked) n e sub f
    (fun x m y k a => (outside x m y k a).1) with good|⟨x,u,d,eq,l,_,r,o,b,_⟩
  · exact good
  have high := (outside x u (r 0) (b 0 (by rw [Fin.val_zero]; omega)) (o.spoke 0)).2
  omega

theorem connected_eleven (linked : ((H).induce (Fives H : Set _)).Preconnected)
    (low : ∀ ⦃x y⦄, (H).Adj x y → (H).degree y = 5 → (H).degree x ≤ 11) :
    TaitColorable G := by
  let a := geometry D sph (unique_edges D sph g six.1) g six
  have b : 12 ≤ (Fives H).card := fives_of_euler a (dual_euler D sph g six)
  refine run_colour D sph g six linked
    (Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 12) b))
    (Finset.Subset.refl _) (by simp) ?_
  intro x out y m e
  have info : 5 ≤ (H).degree x := a.minimum_degree x
  have z : (H).degree x ≠ 5 := fun v => out (Finset.mem_filter.mpr ⟨Finset.mem_univ _,v⟩)
  exact ⟨by omega,low e (Finset.mem_filter.mp m).2⟩

theorem run_gain {s : Finset (Face D)}
    (linked : ((H).induce (s : Set _)).Preconnected) (n : s.Nonempty)
    (sub : s ⊆ Fives H) (few : (Fives H \ s).card < 6)
    (outside : ∀ x ∉ s, ∀ y ∈ s, (H).Adj x y → 6 ≤ (H).degree x ∧ (H).degree x ≤ 11)
    {r : V → F2} {U : Finset V} (state : Narrow G r U) : ∃ q, Better G r q :=
  gain_of_tait g state (run_colour D sph g six linked n sub few outside)

end
end Sphere
end FourColor.Augment.Local.Straight
