import MettapediaFourColor.StraightPoleContinuations

/-!
# Continuations on opposite sides determine both end positions
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

variable [Fintype W] (geo : WheelGeometricDomain.Data R) {v w p q r : W}

open Port.Height.Flood

attribute [local instance] Classical.propDecidable

variable {a b z t : W}

variable {c u : W}


open Port.Wheel Parallel Ternary

open GeometricWheelIndependentHats (seam)
open Fin.NatCast

include geo in
theorem FiveChecks.continuation_tip (h : FiveChecks R) (dp : G.degree p = 5)
    (pa : G.Adj p a) (pb : G.Adj p b) (px : G.Adj p x) (py : G.Adj p y)
    (xa : G.Adj x a) (xb : G.Adj x b) (ya : G.Adj y a)
    (da : 6 ≤ G.degree a) (hi : G.degree a ≤ 7) (db : 6 ≤ G.degree b)
    (cx : Continues G x) (dy : G.degree y = 5) (ne : x ≠ y) (ab : a ≠ b) :
    ∃ t, G.Adj x t ∧ G.Adj b t ∧ p ≠ t ∧ G.degree t = 5 := by
  obtain ⟨t,xt,dt,tp⟩ := cx.step p
  have at' : a ≠ t := by rintro rfl; omega
  have bt : b ≠ t := by rintro rfl; omega
  rcases next_side geo cx.1 px.symm xa xb xt pa pb ab tp.symm at' bt with edge|edge
  · exact False.elim (FiveChecks.linked_four geo h da hi edge xa.symm pa.symm ya.symm
      dt cx.1 dp dy xt.symm px.symm py tp.symm ne)
  exact ⟨t,xt,edge,tp.symm,dt⟩

include geo in
theorem FiveChecks.run_ends (h : FiveChecks R) (prune : Pruned G) (d : G.Dart)
    (num : G.degree d.fst = 0 + 5) (low : ¬SeesEight G d.fst)
    (x : Continues G (places R d (0 : Index 0))) (y : Continues G (places R d (3 : Index 0))) :
    G.degree (seam R geo d num (-(1 : Index 0))) = 5 ∧
    G.degree (seam R geo d num (-(3 : Index 0))) = 5 ∧
    (G.degree (places R d (1 : Index 0)) = 6 ∨ G.degree (places R d (1 : Index 0)) = 7) ∧
    (G.degree (places R d (2 : Index 0)) = 6 ∨ G.degree (places R d (2 : Index 0)) = 7) := by
  let z := places R d (n := 0)
  have size (i : Index 0) (l : i ≠ 0) (r : i ≠ 3) : 6 ≤ G.degree (z i) ∧ G.degree (z i) ≤ 7 := by
    have no := no_third geo prune d num low x y i l r
    have cap : ¬8 ≤ G.degree (z i) := fun c => low ⟨_,petal_adjacent _ _ _,c⟩
    have := geo.minimum_degree (z i)
    unfold z at *
    omega
  have first := size 1 (by decide) (by decide)
  have last := size 2 (by decide) (by decide)
  have top := size 4 (by decide) (by decide)
  have diff {i j : Index 0} (h : i ≠ j) : z i ≠ z j :=
    fun e => h (neg_injective (petal_injective R d geo.cyclic num e))
  have edge (i : Index 0) : G.Adj d.fst (z i) := petal_adjacent R d _
  have f : G.Adj (z 0) (z 4) := (places_adj geo d num 4).symm
  have g : G.Adj (z 3) (z 4) := places_adj geo d num 3
  have b : G.Adj (z 0) (z 1) := places_adj geo d num 0
  have c : G.Adj (z 3) (z 2) := (places_adj geo d num 2).symm
  obtain ⟨l,xl,bl,pl,dl⟩ :=
    FiveChecks.continuation_tip geo h num (edge 4) (edge 1) (edge 0) (edge 3)
      f b g top.1 top.2 first.1 x y.1 (diff (by decide)) (diff (by decide))
  obtain ⟨r,yr,cr,pr,dr⟩ :=
    FiveChecks.continuation_tip geo h num (edge 4) (edge 2) (edge 3) (edge 0)
      g c f top.1 top.2 last.1 y x.1 (diff (by decide)) (diff (by decide))
  refine ⟨outside_five geo d num 1 xl bl pl dl, outside_five geo d num 3 cr yr pr dr,?_⟩
  change (G.degree (z 1) = 6 ∨ G.degree (z 1) = 7) ∧
    (G.degree (z 2) = 6 ∨ G.degree (z 2) = 7)
  omega

include geo in
theorem continuation_tip (h : Guards R) (dp : G.degree p = 5)
    (pa : G.Adj p a) (pb : G.Adj p b) (px : G.Adj p x) (py : G.Adj p y)
    (xa : G.Adj x a) (xb : G.Adj x b) (ya : G.Adj y a)
    (da : 6 ≤ G.degree a) (hi : G.degree a ≤ 7) (db : 6 ≤ G.degree b)
    (cx : Continues G x) (dy : G.degree y = 5) (ne : x ≠ y) (ab : a ≠ b) :
    ∃ t, G.Adj x t ∧ G.Adj b t ∧ p ≠ t ∧ G.degree t = 5 :=
  FiveChecks.continuation_tip geo (h.checks geo) dp pa pb px py xa xb ya da hi db cx dy ne ab

include geo in
theorem run_ends (h : Guards R) (prune : Pruned G) (d : G.Dart)
    (num : G.degree d.fst = 0 + 5) (low : ¬SeesEight G d.fst)
    (x : Continues G (places R d (0 : Index 0))) (y : Continues G (places R d (3 : Index 0))) :
    G.degree (seam R geo d num (-(1 : Index 0))) = 5 ∧
    G.degree (seam R geo d num (-(3 : Index 0))) = 5 ∧
    (G.degree (places R d (1 : Index 0)) = 6 ∨ G.degree (places R d (1 : Index 0)) = 7) ∧
    (G.degree (places R d (2 : Index 0)) = 6 ∨ G.degree (places R d (2 : Index 0)) = 7) :=
  FiveChecks.run_ends geo (h.checks geo) prune d num low x y

end
end FourColor.Augment.Local.Straight.Surround
