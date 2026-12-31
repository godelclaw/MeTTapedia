import MettapediaFourColor.StraightAngleSeven

/-!
# At most one private pentagon on a seven

A pentagon is private here when the centre is its only neighbour of
degree at least seven. The two shorter disk repairs handle distances
one and three. Distance two is the single-turn obstruction.
-/
namespace FourColor.Augment.Local.Straight.Surround.Pay.Singles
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

variable {W : Type} [Finite W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {v : W} {r : Fin 7 → W}

omit [Finite W] in
theorem side {p q : W} (deg : G.degree v = 7) (sole : station G p = soleFive)
    (vp : G.Adj v p) (vq : G.Adj v q) (e : G.Adj p q) : G.degree q ≤ 6 := by
  by_contra! high
  exact (sole_iff.mp sole).2.2 ⟨v,q,vq.ne,vp.symm,deg.ge,e,high⟩

variable (safe : PairChecks R) (shut : NoOpen R) (nt : ¬SoleTurn G)
  (closed : ClosedFree R ∧ ClosedFree (reflect R))

include nt in
omit [Finite W] in
theorem distant {p y q : W} (deg : G.degree v = 7) (sole : station G p = soleFive)
    (vp : G.Adj v p) (vy : G.Adj v y) (vq : G.Adj v q)
    (a : G.Adj p y) (b : G.Adj y q) (ne : p ≠ q) : G.degree q ≠ 5 := by
  intro f
  obtain ⟨d,_,only⟩ := sole_iff.mp sole
  exact nt ⟨p,v,y,q,vp.symm,a,vy,vq,b,ne,d,deg,f,only⟩

include geo shut in
theorem double_end (deg : G.degree v = 7) (row : RimAt R v r)
    (f0 : G.degree (r 0) = 5) (f1 : G.degree (r 1) = 5)
    (s2 : G.degree (r 2) = 6) (s3 : G.degree (r 3) = 6)
    (f4 : G.degree (r 4) = 5) (f5 : G.degree (r 5) = 5) : False := by
  let d : G.Dart := ⟨(v,r 0),row.spoke 0⟩
  have eq : r = places (n := 2) R d := by
    funext j
    induction j using Fin.induction with
    | zero => rfl
    | succ i ih =>
      have e := row.order i.castSucc
      rw [ih] at e
      have h := corner_left_unique e ((ordered geo d (n := 2) deg).order _)
      rw [Fin.coeSucc_eq_succ] at h
      exact h
  have hits : cornerSeven (fun j => G.degree (r j)) :=
    .inr (.inr (.inl ⟨f0,f1,s2,s3,f4,f5⟩))
  rw [eq] at hits
  exact shut d deg (show G.degree (r 0) ≤ 6 by omega) (cornerSeven_open hits)

include geo nt in
omit [Finite W] in
theorem outer (deg : G.degree v = 7) (row : RimAt R v r)
    (first : station G (r 0) = soleFive) : G.degree (r 2) ≠ 5 ∧ G.degree (r 5) ≠ 5 :=
  ⟨distant nt deg first (row.spoke 0) (row.spoke 1) (row.spoke 2)
    (row.edge geo.triangular 0) (row.edge geo.triangular 1) (row.dist.ne (by decide)),
   distant nt deg first (row.spoke 0) (row.spoke 6) (row.spoke 5)
    (row.edge geo.triangular 6).symm (row.edge geo.triangular 5).symm (row.dist.ne (by decide))⟩

include geo safe nt closed

theorem neighbours (deg : G.degree v = 7) (row : RimAt R v r)
    (a : station G (r 0) = soleFive) (b : station G (r 1) = soleFive) : False := by
  have l : G.degree (r 6) ≤ 6 :=
    side deg a (row.spoke 0) (row.spoke 6) (row.edge geo.triangular 6).symm
  have h : G.degree (r 2) ≤ 6 :=
    side deg b (row.spoke 1) (row.spoke 2) (row.edge geo.triangular 1)
  have lh : G.degree (r 6) ≠ 5 := (outer geo nt deg (row.add 1) b).2
  have rh := (outer geo nt deg row a).1
  have := geo.minimum_degree (r 2)
  have := geo.minimum_degree (r 6)
  exact adjacentFlanks geo deg (row.add 5) safe closed.1
    (show G.degree (r 6) = 6 by omega) a b (show G.degree (r 2) = 6 by omega)

include shut
omit safe in
theorem separated (deg : G.degree v = 7) (row : RimAt R v r)
    (a : station G (r 0) = soleFive) (b : station G (r 3) = soleFive) : False := by
  have s1 : G.degree (r 1) ≤ 6 :=
    side deg a (row.spoke 0) (row.spoke 1) (row.edge geo.triangular 0)
  have s2 : G.degree (r 2) ≤ 6 :=
    side deg b (row.spoke 3) (row.spoke 2) (row.edge geo.triangular 2).symm
  have t1 : G.degree (r 1) ≠ 5 := (outer geo nt deg (row.add 3) b).2
  have t2 := (outer geo nt deg row a).1
  have e1 : G.degree (r 1) = 6 := by have := geo.minimum_degree (r 1); omega
  have e2 : G.degree (r 2) = 6 := by have := geo.minimum_degree (r 2); omega
  have p := (sole_iff.mp a).1
  have q := (sole_iff.mp b).1
  have hi : G.degree (r 4) ≤ 6 :=
    side deg b (row.spoke 3) (row.spoke 4) (row.edge geo.triangular 3)
  have lo : G.degree (r 6) ≤ 6 :=
    side deg a (row.spoke 0) (row.spoke 6) (row.edge geo.triangular 6).symm
  by_cases right : G.degree (r 4) = 6
  · exact apartFlank geo deg row closed.1 p e1 e2 b right
  by_cases left : G.degree (r 6) = 6
  · exact apartFlank (reflect_geo geo) deg (backRow row 3) closed.2
      q e2 e1 a left
  exact double_end geo shut deg (row.add 6)
    (show G.degree (r 6) = 5 by have := geo.minimum_degree (r 6); omega)
    p e1 e2 q (show G.degree (r 4) = 5 by have := geo.minimum_degree (r 4); omega)

theorem unique_index (deg : G.degree v = 7) (row : RimAt R v r)
    (a : station G (r 0) = soleFive) (i : Fin 7)
    (b : station G (r i) = soleFive) : i = 0 := by
  fin_cases i
  · rfl
  · exact (neighbours geo safe nt closed deg row a b).elim
  · exact ((outer geo nt deg row a).1 (sole_iff.mp b).1).elim
  · exact (separated geo shut nt closed deg row a b).elim
  · exact (separated geo shut nt closed deg (row.add 4) b a).elim
  · exact ((outer geo nt deg row a).2 (sole_iff.mp b).1).elim
  · exact (neighbours geo safe nt closed deg (row.add 6) b a).elim

def Unique (G : SimpleGraph W) [G.LocallyFinite] :=
  ∀ ⦃v p q⦄, G.degree v = 7 → G.Adj v p → G.Adj v q →
    station G p = soleFive → station G q = soleFive → p = q

theorem unique_seven : Unique G := by
  intro v p q deg vp vq a b
  obtain ⟨r,row,rfl⟩ := RimAt.around geo deg vp
  obtain ⟨i,rfl⟩ := row.covers vq
  rw [unique_index geo safe shut nt closed deg row a i b]

end
end FourColor.Augment.Local.Straight.Surround.Pay.Singles
