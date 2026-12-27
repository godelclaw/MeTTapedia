import MettapediaFourColor.LocalPortDiamondOverlap

/-!
# A second five caps the count on a neighbouring six
-/
namespace FourColor.Augment.Local.Port.Dual.Moment
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

namespace Diamond

open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap Fin.NatCast
variable {W : Type} {G : SimpleGraph W} {R : Data G}
  {x y h t : W} {b : Fin 8 → W} {p q : W → Ink}
variable [G.LocallyFinite] {S : W → Prop} {P : (W → Ink) → Prop}
  {r : Fin 6 → W}
variable {s v : W}

structure Cap (G : SimpleGraph W) [G.LocallyFinite] (S : W → Prop) (s y : W) : Prop where
  free : S s
  six : G.degree s = 6
  other : ∃ v, S v ∧ G.degree v = 5 ∧ G.Adj s v ∧ G.Adj y v

variable [Fintype W] [DecidableEq W] (d : Triple.Blocked R S P)
include d

/-- At a six with two adjacent fives, neither flank may exceed
twice the common count at the two fives. -/
theorem ceiling (row : RimAt R s r) (ss : S s) (a : S (r 0)) (b : S (r 1))
    (l : G.degree (r 0) = 5) (m : G.degree (r 1) = 5) :
    count P G s (r 2) ≤ 2 * count P G s (r 1) ∧
    count P G s (r 5) ≤ 2 * count P G s (r 0) := by
  obtain ⟨u,v⟩ := d.both row ss a b l m
  have t := d.flanks ss row a b l m
  have x : 0 ≤ count P G s (r 4) := nonneg
  have y : 0 ≤ count P G s (r 3) := nonneg
  have e := row.edge d.atlas.geo.triangular 0
  have g : count P G s (r 0) = count P G s (r 1) := by
    rw [symmetric _ _ s (r 0),symmetric _ _ s (r 1),
      d.pentagon a l (row.spoke 0).symm e,d.pentagon b m (row.spoke 1).symm e.symm]
    exact symmetric _ _ _ _
  omega

theorem Cap.bound (cap : Cap G S s y) (sy : S y) (dy : G.degree y = 5)
    (dh : G.degree h = 6) (sh : G.Adj s h) (yh : G.Adj y h) (ys : G.Adj y s) :
    count P G h s ≤ 2 * count P G h y := by
  have geo := d.atlas.geo
  rw [symmetric _ _ h s,symmetric _ _ h y,d.pentagon sy dy yh ys,symmetric _ _ y s]
  obtain ⟨v,sv,dv,adj,edge⟩ := cap.other
  have ne : h ≠ v := fun e => by rw [e,dv] at dh; contradiction
  rcases geo.triangle_facial s y h ys.symm yh sh.symm with f|f
  · obtain ⟨z,row,a,c⟩ := RimAt.start geo cap.six f
    have e : z 2 = v := by
      have g : Corner R s (z 2) y := c ▸ (row.order 1 : Corner R s (z 2) (z 1))
      rcases geo.triangle_facial s y v ys.symm edge adj.symm with t|t
      · exact (ne (corner_right_unique f t)).elim
      exact corner_left_unique g t
    have u := (ceiling d (row.add 1) cap.free (by exact c.symm ▸ sy)
      (by exact e.symm ▸ sv) (by exact c.symm ▸ dy) (by exact e.symm ▸ dv)).2
    change count P G s (z 0) ≤ 2 * count P G s (z 1) at u
    rwa [a,c] at u
  obtain ⟨z,row,a,c⟩ := RimAt.start geo cap.six f
  have e : z 5 = v := by
    have g : Corner R s y (z 5) := a ▸ (row.order 5 : Corner R s (z 0) (z 5))
    rcases geo.triangle_facial s y v ys.symm edge adj.symm with t|t
    · exact corner_right_unique g t
    exact (ne (corner_left_unique f t)).elim
  have u := (ceiling d (row.add 5) cap.free (by exact e.symm ▸ sv)
    (by exact a.symm ▸ sy) (by exact e.symm ▸ dv) (by exact a.symm ▸ dy)).1
  change count P G s (z 1) ≤ 2 * count P G s (z 0) at u
  rwa [a,c] at u

end Diamond

end
end FourColor.Augment.Local.Port.Dual.Moment
