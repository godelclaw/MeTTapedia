import MettapediaFourColor.StraightIsolatedPrice

/-!
# Rotating a low reading and passing across a triangle
-/
namespace FourColor.Augment.Local.Straight.Surround.Pay.Angle.Isolated
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap EvenWheelBoundaryReading
open Port.Height.Flood Port.Wheel.Parallel Port.Dual Port.Dual.Moment
open Port.Wheel.Parallel.Junction Plate Hinge.Branch Station
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
open Port.Wheel Parallel Ternary

variable {W : Type} [Finite W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {v : W} {n : ℕ}

/-- Clockwise neighbour degrees, truncated above six. -/
def look (R : Data G) (d : G.Dart) : View :=
  ⟨code d,nearR R d,farR R d,
    if G.degree d.fst = 5 then 0 else farR R (R.vertexRotation.symm d),
    farL R d,nearL R d⟩

omit [Finite W] in
theorem live (d : G.Dart) : code d ≠ 0 := by
  unfold code
  cases station G d.snd <;> decide

omit [Finite W] in
theorem size (d : G.Dart) (small : G.degree d.fst ≤ 6)
    (lo : 5 ≤ G.degree d.fst) : (look R d).size = G.degree d.fst := by
  have pos : farR R (R.vertexRotation.symm d) ≠ 0 := live _
  unfold look View.size
  dsimp only
  split_ifs <;> omega

include geo
theorem observe (d : G.Dart) (num : G.degree d.fst = n + 5)
    (i : Index n) : look R (spoke R d i) = View.atSite (rowTier R d) i := by
  obtain ⟨l,r,a,b⟩ := window geo d num i
  have e : G.degree d.fst = 5 ↔ n = 0 := by omega
  unfold look View.atSite
  rw [spoke_centre,retreat geo d num,spoke_code,l,r,a,b,(window geo d num (i+1)).2.2.2]
  simp only [e]

theorem observe_zero (d : G.Dart) (num : G.degree d.fst = n + 5) :
    look R d = View.atSite (n := n) (rowTier R d) 0 := by
  rw [← observe geo d num,spoke_zero]

theorem swivel (d : G.Dart) (small : G.degree d.fst ≤ 6) :
    look R (R.vertexRotation d) = (look R d).prev ∧
    look R (R.vertexRotation.symm d) = (look R d).next := by
  have m := geo.minimum_degree d.fst
  rcases (by omega : G.degree d.fst = 0 + 5 ∨ G.degree d.fst = 1 + 5) with h|h
  · have l := advance geo d (n := 0) h 0
    have r := retreat geo d (n := 0) h 0
    rw [spoke_zero] at l r
    rw [l,r,observe geo d (n := 0) h,observe geo d (n := 0) h,
      observe_zero geo d (n := 0) h]
    exact ⟨rfl,rfl⟩
  have l := advance geo d (n := 1) h 0
  have r := retreat geo d (n := 1) h 0
  rw [spoke_zero] at l r
  have nz : rowTier (n := 1) R d (0+1+1+1) ≠ 0 := live (spoke R d (n := 1) (0+1+1+1))
  rw [l,r,observe geo d (n := 1) h,observe geo d (n := 1) h,observe_zero geo d (n := 1) h]
  simp only [View.prev,View.next,View.atSite,one_ne_zero,↓reduceIte,nz]
  exact ⟨rfl,rfl⟩

omit [Finite W] in
/-- At the next spoke the incoming view along the rim has advanced by one. -/
theorem triangle (d : G.Dart) :
    (R.vertexRotation d).symm = R.vertexRotation.symm (R.vertexRotation.symm d.symm).symm := by
  apply R.vertexRotation.injective
  rw [Equiv.apply_symm_apply]
  apply Dart.ext
  apply Prod.ext
  · change (R.vertexRotation (R.vertexRotation d).symm).fst =
      (R.vertexRotation.symm d.symm).snd
    rw [R.vertexRotation_fst,FacialStarCompletion.across_edge R geo.triangular,
      Dart.symm_symm]
    rfl
  have h := congrArg (fun e : G.Dart => e.fst) (geo.triangular d.symm)
  simp only [Dart.symm_symm, R.vertexRotation_fst] at h
  change (R.vertexRotation (R.vertexRotation d).symm).snd = (R.vertexRotation.symm d.symm).fst
  rw [previous_fst]
  exact h

end
end FourColor.Augment.Local.Straight.Surround.Pay.Angle.Isolated
