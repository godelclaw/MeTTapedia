import MettapediaFourColor.StraightRidgeRead
import MettapediaFourColor.StraightRidgeSites

/-!
# The actual rotation at an adjacent high vertex has a blank reading
-/
namespace FourColor.Augment.Local.Straight.Surround.Pay.Angle.Isolated
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap EvenWheelBoundaryReading
open Port.Height.Flood Port.Wheel.Parallel Port.Dual Port.Dual.Moment
open Port.Wheel.Parallel.Junction hiding none
open Plate Hinge.Branch Station
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
open Port.Wheel Parallel Ternary

namespace Ridge
open View

attribute [local instance] Classical.propDecidable
variable {W : Type} [Fintype W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {v : W} {n : ℕ}

omit [Fintype W] in
theorem blank_mem {x : View} (b : Blank x) (le : x.c ≤ 7 ∧ x.r ≤ 7 ∧ x.m ≤ 7 ∧
    x.l ≤ 7 ∧ x.a ≤ 7) : x ∈ localViews := by
  obtain ⟨hb,hc,hr,hm,hl,ha⟩ := b
  have t := clear_view ⟨x.c - 6,by omega⟩ ⟨x.r - 6,by omega⟩ ⟨x.m - 6,by omega⟩
    ⟨x.l - 6,by omega⟩ ⟨x.a - 6,by omega⟩
  simp only [Nat.sub_add_cancel hc,Nat.sub_add_cancel hr,Nat.sub_add_cancel hm,
    Nat.sub_add_cancel hl,Nat.sub_add_cancel ha,← hb] at t
  exact t

variable (quiet : Quiet G)

omit [Fintype W] in
include geo quiet in
theorem blank (d : G.Dart) (high : 7 ≤ G.degree d.snd) (hot : 7 ≤ G.degree d.fst) :
    Blank (look R d) ∧ look R d ∈ localViews := by
  have inv (e : G.Dart) : (R.vertexRotation.symm e).fst = e.fst := by
    simpa using (R.vertexRotation_fst (R.vertexRotation.symm e)).symm
  have read (e : G.Dart) (fix : e.fst = d.fst) : 6 ≤ code e ∧ code e ≤ 7 := by
    have a := e.adj
    rw [fix] at a
    have neq := quiet _ hot _ d.adj high _ a
    have lo := geo.minimum_degree e.snd
    have six := (tier_of lo).2.1
    have big := (tier_of lo).2.2
    unfold code
    rcases (by omega : G.degree e.snd = 6 ∨ 7 ≤ G.degree e.snd) with s|s
    · rw [six.mpr s]; decide
    rw [big.mpr s]; decide
  have h : code d = 7 := (tier_of (geo.minimum_degree _)).2.2.mpr high
  have c := read (R.vertexRotation.symm d) (inv d)
  have r := read (R.vertexRotation.symm (R.vertexRotation.symm d)) (by simp only [inv])
  have m := read (R.vertexRotation.symm (R.vertexRotation.symm (R.vertexRotation.symm d)))
    (by simp only [inv])
  have l := read (R.vertexRotation (R.vertexRotation d)) (by simp only [R.vertexRotation_fst])
  have a := read (R.vertexRotation d) (R.vertexRotation_fst d)
  have t : Blank (look R d) := by
    simp only [look, show G.degree d.fst ≠ 5 by omega, ↓reduceIte]
    exact ⟨h,c.1,r.1,m.1,l.1,a.1⟩
  refine ⟨t,blank_mem t ?_⟩
  simp only [look, show G.degree d.fst ≠ 5 by omega, ↓reduceIte]
  exact ⟨c.2,r.2,m.2,l.2,a.2⟩

end Ridge

end
end FourColor.Augment.Local.Straight.Surround.Pay.Angle.Isolated
