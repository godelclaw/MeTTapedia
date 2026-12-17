import MettapediaFourColor.LocalPass

/-!
# When neither side of the pass is stable

A site that can cool on one side must meet one of the two changed
positions. Comparing two passes forces all such sites on both sides
to meet the same position. There is only one possible site per side.
Turning it leaves a stable field on that side.
-/
namespace FourColor.Augment.Local
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n : ℕ} {a : Labels G n} {s t : V → F2} {x y b z : V}
namespace Pass

theorem shift (g : Geometry G) (h : Pass a s t x y) (d : Hot G s b) (u : ¬(req G s).Adj y b) :
    Pass a (turn (turn s b) y) t b x := by
  have by' : b ≠ y := fun e => h.block g (e ▸ d)
  have k := untouched d by' u
  have low : Low G n (turn (turn s b) y) := by
    rw [commute]
    exact (drop g k).trans_eq (h.swap.height g)
  have m : Low G n (turn s b) := (drop g d).trans h.left
  refine ⟨low,h.right,fun e => h.diff ((a.same h.left m).trans ((a.same m low).trans e)),?_⟩
  rw [commute s b y,twice,h.swap.mid]

theorem attach (g : Geometry G) (h : Pass a s t x y) (d : Hot G s b) :
    G.Adj x b ∨ G.Adj y b :=
  or_iff_not_imp_right.mpr fun k => ((h.shift g d (fun l => k l.1)).adjacent g).symm

theorem lateral (g : Geometry G) (h : Pass a s t x y) (d : Hot G s b) (u : G.Adj x b) :
    Pass a (turn (turn s b) y) t b x :=
  h.shift g d fun k => g.triangle (h.adjacent g) k.1 u.symm

theorem same_hub (g : Geometry G) (h : Pass a s t x y) (d : Hot G s b) (u : G.Adj x b)
    (r : Hot G t z) : G.Adj x z := by
  have v := h.lateral g d u
  rcases h.rev.attach g r with i|i
  · rcases v.rev.attach g r with j|j
    · exact j
    have e := g.square (h.adjacent g) i j.symm u.symm
      (fun q => h.rev.block g (q.symm ▸ r))
    exact (h.block g (e.symm ▸ d)).elim
  exact i

theorem separate (g : Geometry G) (h : Pass a s t x y) (d : Hot G s b)
    (r : Hot G t z) : b ≠ z := by
  rintro rfl
  rcases h.attach g d with i|i
  · exact (h.lateral g d i).rev.block g r
  · exact (h.swap.lateral g d i).rev.block g r

theorem only (g : Geometry G) (h : Pass a s t x y) (d : Hot G s b)
    (r : Hot G t z) (u : G.Adj x b) : ∀ i, Hot G s i → i = b := by
  have j := h.same_hub g d u r
  obtain ⟨m,_,_,all⟩ := last_neighbor g (h.adjacent g) j
    (fun e => h.rev.cold g (e.symm ▸ r))
  have eq (i : V) (w : Hot G s i) : i = m := by
    have l := h.rev.swap.same_hub g r j w
    rcases (all i).mp l with k|k|k
    · exact (h.block g (k ▸ w)).elim
    · exact k
    · exact (h.separate g w r k).elim
  exact fun i w => (eq i w).trans (eq b d).symm

theorem resolved (g : Geometry G) (h : Pass a s t x y) (d : Hot G s b)
    (r : Hot G t z) (u : G.Adj x b) : Good G (turn s b) := by
  apply stable.mpr
  intro i w
  have ne : i ≠ b := by
    rintro rfl
    have k := drop g w
    rw [twice] at k
    exact k.not_ge (drop g d).le
  have bi : G.Adj b i := by
    by_contra absent
    have m := elsewhere absent ne w
    rw [twice] at m
    exact ne (h.only g d r u i m)
  have same : (req G s).Adj x b := by
    by_contra no
    exact g.triangle (h.adjacent g) ((h.swap.shift g d no).adjacent g).symm u.symm
  have away : x ≠ i := by
    rintro rfl
    have old := untouched w u.ne (remove same.symm)
    rw [twice] at old
    exact h.cold g old
  have yi : ¬G.Adj y i := fun l =>
    (show y ≠ b from fun k => h.block g (k.symm ▸ d))
      (g.square (h.adjacent g) l bi.symm u.symm away)
  have iy : i ≠ y := fun k => g.triangle u (k ▸ bi) (h.adjacent g).symm
  have step := h.lateral g d u
  have xi := step.rev.same_hub g r (h.same_hub g d u r) (elsewhere yi iy w)
  exact g.triangle u bi xi.symm

end Pass
end
end FourColor.Augment.Local
