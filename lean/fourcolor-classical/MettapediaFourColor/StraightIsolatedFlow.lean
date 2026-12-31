import MettapediaFourColor.StraightIsolatedRead

/-!
# Conservation of the transfers at a low vertex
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

attribute [local instance] Classical.propDecidable
variable {W : Type} [Fintype W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {v : W} {n : ℕ}

/-- Transfer credit from one spoke to the next by a corner amount.
The difference telescopes on a whole vertex rotation. -/
def shift (R : Data G) (d : G.Dart) : ℤ :=
  View.tilt (look R d) (farL R d.symm) - View.due (look R d) (look R d.symm)

def load (R : Data G) (d : G.Dart) : ℤ :=
  View.quote (look R d) + shift R d - shift R (R.vertexRotation d)

def entry (R : Data G) (d : G.Dart) :=
  if G.degree d.fst ≤ 6 then -load R d else load R d.symm

def net (R : Data G) (v : W) : ℤ := ∑ w, along (entry R) v w

include geo
variable (apart : Independent G) (safe : PairChecks R)

omit [Fintype W] in
theorem no_corner (d : G.Dart) (small : G.degree d.snd ≤ 6) :
    View.due (look R (R.vertexRotation d)) (look R (R.vertexRotation d).symm) = 0 := by
  have b : code d ≠ 7 :=
    fun ht => small.not_gt ((tier_of (geo.minimum_degree d.snd)).2.2.mp ht)
  simp only [View.due,look,nearR,Equiv.symm_apply_apply,b,↓reduceIte]

omit [Fintype W] in
theorem cross_load [Finite W] (d : G.Dart) (small : G.degree d.fst ≤ 6)
    (low : G.degree d.snd ≤ 6) : load R d = View.send (look R d) (look R d.symm) := by
  unfold load shift View.send
  rw [no_corner geo d low,opposite geo,(swivel geo d small).1]
  change _ = _ + View.tilt _ (farL R d.symm) - View.tilt _ (farR R d.symm) - _
  omega

omit [Fintype W] in
theorem size_code (d : G.Dart) (small : G.degree d.fst ≤ 6) :
    (look R d).size = code d.symm := by
  have lo := geo.minimum_degree d.fst
  rw [size d small lo]
  rcases (by omega : G.degree d.fst = 5 ∨ G.degree d.fst = 6) with a|a
  · exact a.trans ((tier_of lo).1.mpr a).symm
  exact a.trans ((tier_of lo).2.1.mpr a).symm

include apart safe in
omit [Fintype W] in
theorem balanced [Finite W] (d : G.Dart) (small : G.degree d.fst ≤ 6) (low : G.degree d.snd ≤ 6) :
    load R d + load R d.symm ≤ 0 := by
  rw [cross_load geo d small low,cross_load geo d.symm low small,Dart.symm_symm]
  refine View.low_edge (reading geo apart safe d small).1
    (reading geo apart safe d.symm low).1 ⟨?_,size_code geo d small,?_,?_⟩
  · rw [size_code geo d.symm low,Dart.symm_symm]; rfl
  · exact (back geo d).symm
  exact (other geo d).symm

include apart safe in
omit [Fintype W] in
theorem edge [Finite W] (d : G.Dart) : 0 ≤ entry R d + entry R d.symm := by
  simp only [entry,Dart.symm_symm]
  change 0 ≤ (if G.degree d.fst ≤ 6 then -load R d else load R d.symm) +
    (if G.degree d.snd ≤ 6 then -load R d.symm else load R d)
  split_ifs with a b b
  · have := balanced geo apart safe d a b
    omega
  · omega
  · omega
  exact (apart _ (by exact Nat.lt_of_not_ge a) ⟨_,d.adj,Nat.lt_of_not_ge b⟩).elim

include apart safe in
theorem nonnegative : 0 ≤ ∑ v, net R v := by
  have pos (v w : W) :
      0 ≤ along (entry R) v w + along (entry R) w v := by
    by_cases a : G.Adj v w
    · simp only [along,dite_eq_left a,dite_eq_left a.symm]
      exact edge geo apart safe ⟨(v,w),a⟩
    simp [along,a,mt Adj.symm a]
  have t := Finset.sum_nonneg (s := Finset.univ) fun v _ =>
    Finset.sum_nonneg (s := Finset.univ) fun w _ => pos v w
  simp only [Finset.sum_add_distrib] at t
  conv_rhs at t => rhs; rw [Finset.sum_comm]
  unfold net
  omega

theorem paid (d : G.Dart) (num : G.degree d.fst = n + 5)
    (small : G.degree d.fst ≤ 6) :
    net R d.fst = -∑ i : Index n, View.quote (look R (spoke R d i)) := by
  have h (i : Index n) : entry R (spoke R d i) =
      -(View.quote (look R (spoke R d i)) + shift R (spoke R d i) -
      shift R (spoke R d (i-1))) := by
    rw [entry,spoke_centre,ite_eq_left small,load,advance geo d num]
  have t : ∑ i : Index n, shift R (spoke R d (i-1)) =
      ∑ i : Index n, shift R (spoke R d i) :=
    Equiv.sum_comp (Equiv.subRight (1 : Index n)) (fun i => shift R (spoke R d i))
  rw [net,scan geo (entry R) d num]
  simp only [h,Finset.sum_neg_distrib,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,t,add_sub_cancel_right]

include apart safe in
theorem payment (l : G.degree v ≤ 6) : net R v + unpaid G v ≤ 0 := by
  have m := geo.minimum_degree v
  obtain ⟨x,e⟩ := (degree_pos_iff_exists_adj (G := G) (v := v)).mp (by omega)
  let d : G.Dart := ⟨(v,x),e⟩
  have h : G.degree d.fst = G.degree d.fst - 5 + 5 := (Nat.sub_add_cancel m).symm
  change net R d.fst + unpaid G d.fst ≤ 0
  have := (reading geo apart safe d l).2
  rw [paid geo d h l]
  omega

end
end FourColor.Augment.Local.Straight.Surround.Pay.Angle.Isolated
