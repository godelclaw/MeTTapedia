import MettapediaFourColor.AngleCircleRules

/-!
# Reading the outer ring in the geometric order
-/
namespace FourColor.Augment.Local.Straight.Surround.Pay.Angle.Circle
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open Port Port.Wheel.Parallel Port.Dual Port.Dual.Moment
open Station Ternary EvenWheelBoundaryReading
set_option backward.isDefEq.respectTransparency false

abbrev layer : Stage := base.extend.cut 19

abbrev Patch := Fan Halo

def Ready (x : Patch) :=
  fitsAround (spin turnWord) layer.pairs x ∧ layer.closes x

variable {B D V : Book} {x y : Patch}
  (ok : certified rootMoves D 9 starts)
  (all : (allLabels D).all (indexed V))
  (test : certified travel B 19 (borders D V))

include ok all test in
theorem keep_border {u v : Halo} (h : layer.pairs u v) :
    mark v ∈ kept B (mark u) := by
  exact List.mem_filterMap.mpr ⟨(mark v,0),lasting (border_rep ok all) test h,rfl⟩

theorem endpoints {u v : Halo} (h : layer.pairs u v) : Good u ∧ Good v := by
  have a := halos (prior (S := base.extend) h)
  exact ⟨a.1,a.2.1⟩

theorem Ready.zero (r : Ready x) : layer.pairs x.1 (x.2 0) := by
  simpa only [zpow_zero,Equiv.Perm.one_apply] using (r.1 0).1

theorem Ready.good (r : Ready x) : Good x.1 := (endpoints r.zero).1

theorem Ready.middle (r : Ready x) (j : ℤ) :
    Good (((spin turnWord) ^ j) x.1) ∧ Good (x.2 j) := endpoints (r.1 j).1

def source (x : Patch) (i : ℤ) := mark (((spin turnWord) ^ (-i)) x.1)
def target (x : Patch) (i : ℤ) := mark (x.2 (-i))

include ok all test in
theorem Ready.formed (r : Ready x) :
    Formed (reverseRing B) (source x) (target x) x.1.1.1 := by
  refine ⟨fun i => keep_border ok all test (r.1 (-i)).1,?_,?_,?_⟩
  · intro i
    change behind (mark _) = mark _
    rw [behind_mark (r.middle (-i)).1,show -(i+1) = -1 + -i by omega,zpow_add,
      zpow_neg_one,Equiv.Perm.inv_def,Equiv.Perm.mul_apply]
  · intro i
    change (kept B (behind (mark (x.2 (-(i+1)))))).contains (ahead (mark (x.2 (-i)))) = true
    rw [behind_mark (r.middle _).2,ahead_mark (r.middle _).2,List.contains_iff_mem]
    have h := (r.1 (-(i+1))).2
    rw [show -(i+1)+1 = -i by omega] at h
    exact keep_border ok all test h
  · have e := r.2 (-(x.1.1.1:ℤ))
    change x.2 (-(x.1.1.1:ℤ) + (x.1.1.1:ℤ)) = _ at e
    rw [neg_add_cancel] at e
    rw [target,target,neg_zero,e]

theorem spin_back (x : Patch) (n : ℕ) :
    ((layer.extend.step.symm ^ n) x : Patch) =
      (((spin turnWord) ^ (-(n:ℤ))) x.1,fun j => x.2 (j - n)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',Equiv.Perm.mul_apply,ih,Nat.cast_succ,
      show -((n:ℤ)+1) = -1 + -(n:ℤ) by omega,zpow_add,zpow_neg_one,Equiv.Perm.inv_def,
      Equiv.Perm.mul_apply]
    refine Prod.ext rfl (funext fun j => ?_)
    change x.2 (j-1-(n:ℤ)) = x.2 (j-((n:ℤ)+1))
    exact congrArg x.2 (by omega)

end FourColor.Augment.Local.Straight.Surround.Pay.Angle.Circle
