import MettapediaFourColor.StraightAngleJoin

/-!
# Total amounts in the two directions of each edge
-/
namespace FourColor.Augment.Local.Straight.Surround.Pay.Angle
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap EvenWheelBoundaryReading
open Port.Height.Flood Port.Wheel.Parallel Port.Dual Port.Dual.Moment
open Port.Wheel.Parallel.Junction Plate Hinge.Branch Station
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open Port.Wheel Parallel Ternary

variable {W : Type} [Fintype W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {v : W} {n : ℕ}

/-- Low vertices send their quoted prices. A large vertex receives
exactly the small neighbour's price. There is no charge between large
vertices. We allow a low edge to have slack. -/
def entry (R : Data G) (d : G.Dart) : ℤ :=
  if G.degree d.fst ≤ 6 then -ask R d else if G.degree d.snd ≤ 6 then ask R d.symm else 0

def along (f : G.Dart → ℤ) (v w : W) : ℤ :=
  if a : G.Adj v w then f ⟨(v,w),a⟩ else 0

abbrev fromTo (R : Data G) := along (entry R)

def net (R : Data G) (v : W) := ∑ w, fromTo R v w

include geo
variable (safe : Guards R)

include safe in
theorem cross56 (d : G.Dart) (a : G.degree d.fst = 5) (b : G.degree d.snd = 6) :
    ask R d + ask R d.symm ≤ 0 := by
  have x : centre d = 5 := (tier_of (geo.minimum_degree _)).1.mpr a
  have y : code d = 6 := (tier_of (geo.minimum_degree _)).2.1.mpr b
  simp only [ask, show centre d.symm = code d from rfl, show code d.symm = centre d from rfl,
    other geo,back geo,Dart.symm_symm,x,y]
  exact send56 (isTag _) (isTag _) (isTag _) (isTag _) (isTag _) (isTag _)
    (linked geo d safe a b)

include safe in
theorem cross66 (d : G.Dart) (a : G.degree d.fst = 6) (b : G.degree d.snd = 6) :
    ask R d + ask R d.symm ≤ 0 := by
  have x : centre d = 6 := (tier_of (geo.minimum_degree _)).2.1.mpr a
  have y : code d = 6 := (tier_of (geo.minimum_degree _)).2.1.mpr b
  have h := side geo d.symm safe b x
  rw [other geo,back geo] at h
  simp only [ask, show centre d.symm = code d from rfl, show code d.symm = centre d from rfl,
    other geo,back geo,Dart.symm_symm,x,y]
  exact send66 (isTag _) (isTag _) (isTag _) (isTag _) (isTag _) (isTag _)
    (side geo d safe a y) h

include safe in
theorem edge (d : G.Dart) : 0 ≤ entry R d + entry R d.symm := by
  simp only [entry,Dart.symm_symm]
  change 0 ≤ (if G.degree d.fst ≤ 6 then -ask R d else if G.degree d.snd ≤ 6 then
      ask R d.symm else 0) +
    (if G.degree d.snd ≤ 6 then -ask R d.symm else if G.degree d.fst ≤ 6 then ask R d else 0)
  by_cases a : G.degree d.fst ≤ 6
  case neg => split_ifs <;> omega
  by_cases b : G.degree d.snd ≤ 6
  case neg => split_ifs; omega
  rw [ite_eq_left a,ite_eq_left b]
  have x := geo.minimum_degree d.fst
  have y := geo.minimum_degree d.snd
  rcases (by omega : G.degree d.fst = 5 ∨ G.degree d.fst = 6) with p|p <;>
    rcases (by omega : G.degree d.snd = 5 ∨ G.degree d.snd = 6) with q|q
  · have s : centre d = 5 := (tier_of x).1.mpr p
    have t : code d = 5 := (tier_of y).1.mpr q
    simp only [ask, show centre d.symm = code d from rfl, show code d.symm = centre d from rfl,
      s,t,send55,neg_zero,add_zero,le_refl]
  · have := cross56 geo safe d p q
    omega
  · have h := cross56 geo safe d.symm q p
    rw [Dart.symm_symm] at h
    omega
  · have := cross66 geo safe d p q
    omega

include safe in
theorem nonnegative : 0 ≤ ∑ v, net R v := by
  have pos (v w : W) : 0 ≤ fromTo R v w + fromTo R w v := by
    by_cases a : G.Adj v w
    · simp only [fromTo,along,dite_eq_left a,dite_eq_left a.symm]
      exact edge geo safe ⟨(v,w),a⟩
    simp [fromTo,along,a,mt Adj.symm a]
  have t := Finset.sum_nonneg (s := Finset.univ) fun v _ =>
    Finset.sum_nonneg (s := Finset.univ) fun w _ => pos v w
  simp only [Finset.sum_add_distrib] at t
  conv_rhs at t => rhs; rw [Finset.sum_comm]
  unfold net
  omega

theorem scan (f : G.Dart → ℤ) (d : G.Dart) (num : G.degree d.fst = n + 5) :
    (∑ y, along f d.fst y) = ∑ i : Index n, f (spoke R d i) := by
  have row : (∑ y, along f d.fst y) = ∑ v ∈ G.neighborFinset d.fst, along f d.fst v := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro w _ nw
    simp only [mem_neighborFinset] at nw
    simp [along,nw]
  rw [row,around_sum (R := R) d num geo.cyclic,← Equiv.sum_comp
    (Equiv.addRight (1 : Index n)) (fun i => f (spoke R d i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  have t : ∀ e : G.Dart, along f e.fst e.snd = f e := by
    intro e
    unfold along
    rw [dite_eq_left e.adj]
  have e := t (spoke R d (i+1))
  rw [spoke_centre] at e
  exact e

theorem read (d : G.Dart) (num : G.degree d.fst = n + 5) :
    net R d.fst = ∑ i : Index n, entry R (spoke R d i) :=
  scan geo (entry R) d num

end
end FourColor.Augment.Local.Straight.Surround.Pay.Angle
