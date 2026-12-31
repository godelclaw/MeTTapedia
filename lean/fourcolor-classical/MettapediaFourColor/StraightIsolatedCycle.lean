import MettapediaFourColor.StraightIsolatedSpacing

/-!
# The cyclic sequence read around a large vertex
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


theorem View.size_plain (u : View) : u.plain.size = u.size := by
  by_cases m : u.m = 4 <;> simp [size,plain,m]

variable {W : Type} [Fintype W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {v : W} {n : ℕ}


variable (apart : Independent G) (safe : PairChecks R) (h : StripRules R)
    (d : G.Dart) (num : G.degree d.fst = n + 5) (high : 7 ≤ G.degree d.fst)
local notation "z" => (places R d : Index n → W)
local notation "x" => (rim R d : Index n → View)

include geo apart num high

omit [Fintype W] num in
theorem rim_read [Finite W] (i : Index n) :
    (x i).size = G.degree (z i) ∧ code (spoke R d i) = (x i).size := by
  have sm := small_spoke (R := R) apart d high i
  have lo := geo.minimum_degree (spoke R d i).snd
  refine ⟨size _ sm lo, ?_⟩
  rw [rim,size _ sm lo,code]
  obtain ⟨f,s,_⟩ := tier_of lo
  change tier (station G (spoke R d i).snd) = G.degree (spoke R d i).snd
  omega

include safe h in
theorem named_rim (i : Index n) :
    ∃ u, Named G (z i) (z (i - 1)) (z (i + 1)) (x i) u := by
  let e := spoke R d i
  have hi : 7 ≤ G.degree e.fst := by
    rw [show e = spoke R d i from rfl,spoke_centre]; exact high
  have t := name geo e.symm h.toLastRules hi
    (reading geo apart safe e.symm (low_snd e hi apart)).1
  rw [FacialStarCompletion.across_edge R geo.triangular e.symm,Dart.symm_symm,
      ← FacialStarCompletion.across_edge R geo.triangular e] at t
  simp only [e,advance geo d num,retreat geo d num] at t
  exact t

include h in
theorem linked (u : Index n → View)
    (ok : ∀ i, Named G (z i) (z (i - 1)) (z (i + 1)) (x i) (u i)) (i : Index n) :
    View.Link (u i) (u (i + 1)) := by
  have a := ok i
  have b := ok (i + 1)
  rw [add_sub_cancel_right] at b
  have left : (x i).a = (x (i + 1)).size := by
    change nearL R (spoke R d i).symm = _
    rw [other geo,nearR,retreat geo d num]
    exact (rim_read geo apart d high (i + 1)).2
  have right : (x (i + 1)).c = (x i).size := by
    change nearR R (spoke R d (i + 1)).symm = _
    rw [back geo,nearL,advance geo d num,add_sub_cancel_right]
    exact (rim_read geo apart d high i).2
  have shared : (x i).l = (x (i + 1)).r := by
    change farL R (spoke R d i).symm = farR R (spoke R d (i + 1)).symm
    rw [jump geo d num (i + 1),add_sub_cancel_right]
  rw [← a.read,← b.read] at left right shared
  rw [View.size_plain] at left right
  refine ⟨left,right.symm,?_,?_⟩
  · have eq : (u i).l = 4 ↔ (u (i + 1)).r = 4 := by
      rw [a.last,b.front]
      constructor <;> rintro ⟨p,hp,e,f⟩ <;> exact ⟨p,hp,f,e⟩
    by_cases c : (u i).l = 4
    · exact c.trans (eq.mp c).symm
    simpa [View.plain,c,mt eq.mpr c] using shared
  rw [a.away,b.away,a.back,b.back]
  exact spaced geo h d num high i


end
end FourColor.Augment.Local.Straight.Surround.Pay.Angle.Isolated
