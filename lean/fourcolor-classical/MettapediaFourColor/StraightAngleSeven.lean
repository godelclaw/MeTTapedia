import MettapediaFourColor.StraightAngleRows

/-!
# The seven case, including two shared ends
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

include geo in
theorem seven_price (noTurn : ¬SoleTurn G) (d : G.Dart) (num : G.degree d.fst = 7) :
    net R d.fst ≤ sevenCost (rowTier R d) := by
  rw [read geo d (n := 2) num]
  refine Finset.sum_le_sum fun i _ => upper_at geo d num num.ge i _ ?_
  intro shared five
  simp only [forced,decide_eq_true_eq,rowTier,(tier_of (geo.minimum_degree _)).1] at shared five
  have t := not_private geo noTurn d num (i-1)
  rw [sub_add_cancel] at t
  exact t five shared

include geo in
theorem when_shared (d : G.Dart) (num : G.degree d.fst = 7)
    (j : Index 2) (five : rowTier R d j = 5)
    (more : station G (places R d j) ≠ soleFive) :
    net R d.fst ≤ shared (rowTier R d) j := by
  rw [read geo d (n := 2) num]
  refine Finset.sum_le_sum fun i _ => upper_at geo d num num.ge i _ ?_
  intro e _
  rw [of_decide_eq_true e]
  by_contra only
  exact more (sole_iff.mpr ⟨(tier_of (geo.minimum_degree _)).1.mp five,
    ⟨d.fst,(petal_adjacent R d _).symm,num.ge⟩,only⟩)

include geo in
omit [Fintype W] in
theorem no_toll [Finite W] {a : W} {r : Fin 7 → W} (no : ¬Supplies R)
    (num : G.degree a = 7) (o : RimAt R a r) :
    ¬toll (fun i => tier (station G (r i))) := by
  let _ := Fintype.ofFinite W
  have low {x : W} (h : tier (station G x) ≤ 6) : G.degree x ≤ 6 :=
    Nat.le_of_not_gt fun t => (show ¬ 7 ≤ 6 by decide)
      (((tier_of (geo.minimum_degree x)).2.2.mpr t).symm.trans_le h)
  rintro ⟨p,m,n,h⟩
  apply Toll.seven geo no num o ((tier_of (geo.minimum_degree _)).1.mp p)
    ((tier_of (geo.minimum_degree _)).2.1.mp m) (low n)
  simp only [(tier_of (geo.minimum_degree _)).1, (tier_of (geo.minimum_degree _)).2.1] at h
  rcases h with u|⟨j,s,l,q⟩
  · exact .inl u
  exact .inr ⟨low j,s,l,q⟩

include geo in
theorem resolve (safe : Guards R) (no : ¬Supplies R)
    (d : G.Dart) (num : G.degree d.fst = 7)
    {cut : ℤ} (high : cut < net R d.fst) (alt : forks (rowTier R d) cut) : False := by
  let r := places (n := 2) R d
  have row : RimAt R d.fst r := ordered geo d num
  have need (j : Index 2) (five : rowTier R d j = 5)
      (bd : shared (rowTier R d) j ≤ cut) : station G (r j) = soleFive := by
    by_contra later
    exact high.not_ge ((when_shared geo d num j five later).trans bd)
  have f (i : Index 2) := tier_of (geo.minimum_degree (r i))
  have stopped := Wide.sides no
  rcases alt with ⟨a,b,c,e,i,j,u,v⟩|⟨a,b,c,e,i,j,u⟩|⟨a,b,c,e,i,j,u⟩
  · exact adjacentBlocked geo num row safe stopped.1
      ((f 0).2.1.mp a) ((f 1).2.1.mp b) (need 2 c u) (need 3 e v)
      ((f 4).2.1.mp i) ((f 5).2.1.mp j)
  · exact apartBlocked geo num row stopped.1
      ((f 0).1.mp a) ((f 1).2.1.mp b) ((f 2).2.1.mp c) (need 3 e u)
      ((f 4).2.1.mp i) ((f 5).2.1.mp j)
  · exact apartBlocked (reflect_geo geo) num (backRow row 5) stopped.2
      ((f 5).1.mp j) ((f 4).2.1.mp i) ((f 3).2.1.mp e) (need 2 c u)
      ((f 1).2.1.mp b) ((f 0).2.1.mp a)

open EndCount
variable {a : W}

include geo in
theorem seven_net (h : Guards R) (noTurn : ¬SoleTurn G) (quiet : QuietWings G)
    (no : ¬Supplies R) (seven : G.degree a = 7) :
    net R a ≤ sevenCap (largeDegree G a) := by
  have high : 7 ≤ G.degree a := seven.ge
  by_contra! breach
  by_cases touch : Touch G a
  case neg =>
    have lone := touch
    obtain ⟨x,e⟩ := (degree_pos_iff_exists_adj (G := G) (v := a)).mp (by omega)
    let d : G.Dart := ⟨(a,x),e⟩
    have shape : rowTier (n := 2) R d = fun _ => 6 := by
      funext i
      have ax : G.Adj a (places R d i) := petal_adjacent R d _
      have lb := geo.minimum_degree (places R d i)
      have no : G.degree (places R d i) ≠ 5 :=
        fun q => h.bad a high lone (single_seven seven lone ax q)
      have ub : ¬7 ≤ G.degree (places R d i) := fun q => lone ⟨_,ax,q⟩
      exact (tier_of lb).2.1.mpr (by omega)
    have bd := seven_price geo noTurn d seven
    rw [shape] at bd
    have no : largeDegree G a = 0 := Nat.eq_zero_of_not_pos (mt large_iff.mp lone)
    rw [no] at breach
    exact breach.not_ge (bd.trans (by decide +kernel))
  obtain ⟨x,e,big⟩ := touch
  obtain ⟨d,hd,last⟩ := expose (n := 2) (R := R) e.symm
  subst a
  let f : Index 2 → ℕ := rowTier R d
  let c (i : Index 2) := tag (station G (places R d i))
  have read (i : Index 2) : degreeTag (c i) = f i := tag_tier _
  have shape : ![degreeTag (c 0),degreeTag (c 1),degreeTag (c 2),degreeTag (c 3),
      degreeTag (c 4),degreeTag (c 5),7] = f := by
    funext i
    fin_cases i <;> try exact read _
    exact ((tier_of (geo.minimum_degree (places R d (6 : Index 2)))).2.2.mpr
      (show 7 ≤ G.degree (petal R d (-Arc.last 2)) by rwa [last])).symm
  have test := seven_check (c 0) (c 1) (c 2) (c 3) (c 4) (c 5)
  dsimp only at test
  rw [shape] at test
  have bd := seven_price geo noTurn d seven
  rw [← read_tops geo d (n := 2) seven] at breach
  rcases test (breach.trans_le bd) with ⟨j,w⟩|six|⟨low,m⟩|alt|t|t
  · simp only [f,rowTier,(tier_of (geo.minimum_degree _)).1] at w
    exact (h.shut (four_window geo d seven j w))
  · exact cannot_land geo quiet d seven six
  · have small : G.degree d.snd ≤ 6 := by
      have u : ¬7 ≤ G.degree (places R d (0 : Index 2)) :=
        fun high => low ((tier_of (geo.minimum_degree _)).2.2.mpr high)
      change ¬7 ≤ G.degree ((R.vertexRotation ^ (0 : ℕ)) d).snd at u
      rw [pow_zero] at u
      exact Nat.le_of_not_gt u
    simp only [cornerSeven,twoGaps,shortPass,f,rowTier,(tier_of (geo.minimum_degree _)).1,
      (tier_of (geo.minimum_degree _)).2.1] at m
    rcases m with l|r|s
    · exact (h.closed d seven small (cornerSeven_open l))
    · exact (h.closed d seven small (twoGaps_open r))
    exact h.closed d seven small (shortPass_open s)
  · exact resolve geo h no d seven breach alt
  · exact no_toll geo no seven (ordered geo d (n := 2) seven) t
  have back : ¬Supplies (reflect R) := by
    rintro ⟨P,hP,z,u|u⟩
    · exact no ⟨P,hP,z,.inr u⟩
    exact no ⟨P,hP,z,.inl u⟩
  exact no_toll (reflect_geo geo) back seven (backRow (ordered geo d (n := 2) seven) 5) t


end
end FourColor.Augment.Local.Straight.Surround.Pay.Angle
