import MettapediaFourColor.AngleCircleFits

/-!
# A shared edge choice closes the complete geometric scan
-/
namespace FourColor.Augment.Local.Straight.Surround.Pay.Angle.Circle
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open Port Port.Wheel.Parallel Port.Dual Port.Dual.Moment
open Station Ternary EvenWheelBoundaryReading
set_option backward.isDefEq.respectTransparency false

variable (p : Rule) {x : Patch}

def reading (x : Patch) := p.bit (mark x.1) (mark (x.2 0))

theorem cycle_bits (x : Patch) (i : ℤ) (d : ℕ) :
    follow (takeBits p) (source x) (target x) i d =
      (List.range d).map (fun n : ℕ => p.bit (source x (i+n)) (target x (i+n))) := by
  induction d generalizing i with
  | zero => rfl
  | succ d ih =>
    rw [follow,ih,List.range_succ_eq_map,List.map_cons,List.map_map]
    simp only [takeBits,Nat.cast_zero,add_zero,Function.comp_def,Nat.cast_succ,add_assoc,
      add_comm (1:ℤ)]

theorem full_scan (x : Patch) :
    follow (takeBits p) (source x) (target x) 0 x.1.1.1 =
      scanBits layer.extend (reading p) x := by
  rw [cycle_bits,scanBits]
  apply List.map_congr_left
  intro i _
  rw [reading,spin_back]
  simp only [source,target,zero_add,zero_sub]

variable {B D V : Book}
  (ok : certified rootMoves D 9 starts)
  (all : (allLabels D).all (indexed V))
  (test : certified travel B 19 (borders D V))
  (valid : (allLabels D).all (serves p B))

include ok all test in
theorem read_closed (r : Ready x) (c : closed p B (mark x.1)) :
    EdgeTurn.run (scanBits layer.extend (reading p) x) = 0 := by
  have sm := (regular (centre r.good).here).lower
  have m := (r.formed ok all test).complete (takeBits p) (by omega)
  rw [full_scan] at m
  have v : source x 0 = mark x.1 := by simp [source]
  rw [v,← width_mark r.good] at m
  exact of_decide_eq_true (List.all_eq_true.mp c _ m)

include ok all test valid in
theorem approved (r : Ready x) :
    p.kind (mark (spin turnWord x.1)) = p.kind (mark x.1) ∧
    p.kind (mark (x.2 0)) = p.kind (mark x.1) ∧ purpose p B (mark x.1) := by
  rw [← ahead_mark r.good]
  exact serves_at p (List.all_eq_true.mp valid _ (r.good.listed ok))
    (keep_border ok all test r.zero)

end FourColor.Augment.Local.Straight.Surround.Pay.Angle.Circle
