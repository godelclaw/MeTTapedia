import MettapediaFourColor.StraightIsolatedFlow

/-!
# Adding the prices along one large rim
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

variable {W : Type} [Fintype W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {v : W} {n : ℕ}

variable (apart : Independent G)

/-- At each rim site point the view back at the large centre. -/
def rim (R : Data G) (d : G.Dart) (i : Index n) :=
  look R (spoke R d i).symm

omit [Fintype W] in
theorem low_snd (d : G.Dart) (h : 7 ≤ G.degree d.fst) (sep : Independent G) :
    G.degree d.snd ≤ 6 :=
  le_of_not_gt fun t => sep _ h ⟨_,d.adj,t⟩

include geo
omit [Fintype W] in
theorem adjacent_prices [Finite W] (d : G.Dart)
    (low : G.degree d.fst ≤ 6) (big : 7 ≤ G.degree d.snd)
    (left : G.degree (R.vertexRotation d).snd ≤ 6)
    (right : G.degree (R.vertexRotation.symm d).snd ≤ 6) :
    entry R d.symm =
      (look R d).quote + View.corner (look R d) (look R (R.vertexRotation.symm d.symm).symm) +
        View.tilt (look R d) (farL R d.symm) -
        View.tilt (look R d).prev (farR R d.symm) := by
  let e := R.vertexRotation d
  have lm : G.degree e.fst ≤ 6 := by
    unfold e
    rw [R.vertexRotation_fst]
    exact low
  have big' : (look R e).c = 7 := by
    change code (R.vertexRotation.symm (R.vertexRotation d)) = 7
    rw [Equiv.symm_apply_apply]
    exact (tier_of (geo.minimum_degree d.snd)).2.2.mpr big
  have side : (look R d).c ≠ 7 :=
    fun ht => right.not_gt ((tier_of (geo.minimum_degree _)).2.2.mp ht)
  have pay : View.due (look R e) (look R e.symm) =
      View.corner (look R d) (look R (R.vertexRotation.symm d.symm).symm) := by
    rw [View.due,ite_eq_left big',← (swivel geo e lm).2,← (swivel geo e.symm left).1]
    simp only [e,triangle geo d,Equiv.symm_apply_apply,Equiv.apply_symm_apply]
  have no : View.due (look R d) (look R d.symm) = 0 := ite_eq_right side
  have top : ¬ G.degree d.symm.fst ≤ 6 := Nat.not_le.mpr big
  rw [entry,ite_eq_right top,Dart.symm_symm,load,shift,shift,pay,no,
    opposite geo,(swivel geo d low).1]
  omega

variable (d : G.Dart) (num : G.degree d.fst = n + 5)
    (high : 7 ≤ G.degree d.fst)
include apart num high

omit [Fintype W] geo num in
theorem small_spoke (i : Index n) :
    G.degree (spoke R d i).snd ≤ 6 :=
  low_snd _ (by rw [spoke_centre]; exact high) apart

omit [Fintype W] in
theorem entry_at [Finite W] (i : Index n) :
    entry R (spoke R d i) =
      (rim R d i).quote + View.corner (rim R d i) (rim R d (i+1)) +
        View.tilt (rim R d i) (rim R d (i-1)).c -
        View.tilt (rim R d i).prev (rim R d (i+1)).a := by
  let e := spoke R d i
  have h : 7 ≤ G.degree e.fst := by rw [show e = spoke R d i from rfl,spoke_centre]; exact high
  have l : G.degree (R.vertexRotation e.symm).snd ≤ 6 := by
    rw [← FacialStarCompletion.across_edge R geo.triangular e]
    exact low_snd _ (by rw [previous_fst]; exact h) apart
  have r : G.degree (R.vertexRotation.symm e.symm).snd ≤ 6 := by
    rw [FacialStarCompletion.across_edge R geo.triangular,Dart.symm_symm]
    exact low_snd _ (by rw [R.vertexRotation_fst]; exact h) apart
  have eq := adjacent_prices geo e.symm (low_snd e h apart) h l r
  have a : (rim R d (i+1)).a = farR R e := by
    change nearL R (spoke R d (i+1)).symm = _
    rw [other geo,← retreat geo d num]
    rfl
  have c : (rim R d (i-1)).c = farL R e := by
    change nearR R (spoke R d (i-1)).symm = _
    rw [back geo,← advance geo d num]
    rfl
  rw [a,c]
  simp only [e,Dart.symm_symm,retreat geo d num] at eq
  exact eq

theorem read_high :
    net R d.fst = ∑ i : Index n, View.receive (rim R d i) (rim R d (i+1)) := by
  let t (i : Index n) := View.tilt (rim R d i) (rim R d (i-1)).c
  have e : ∑ i : Index n, t (i+1) = ∑ i, t i :=
    Equiv.sum_comp (Equiv.addRight (1 : Index n)) t
  simp only [t,add_sub_cancel_right] at e
  rw [net,scan geo (entry R) d num]
  simp only [entry_at geo apart d num high,View.receive,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,e]

end
end FourColor.Augment.Local.Straight.Surround.Pay.Angle.Isolated
