import MettapediaFourColor.LocalSiteBelt

/-!
# A return through an arbitrary chain of hexagons

Retain a perfect matching F. Its spokes join two rails. Each cell has
one edge on the first rail and three on the second. Two ports lie on
the longer side. In the exterior, join the last port of each cell to
the first port of the next. A connection between the two remaining
ports completes the exchange, however many cells intervene.

There is one partner H and one exterior throughout. A port connection
is reachability in that same exterior, with no bound on path length.
-/
namespace FourColor.Augment.Local.Cap
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} {G F H A : SimpleGraph V} {x y u v a b r s w d z : V}

def Away (x y v : V) := v ≠ x ∧ v ≠ y

/-- The two horizontal arcs are u-r and v-a-b-s. The right spoke is r-s. -/
structure Cell (G F : SimpleGraph V) (x y u v a b r s : V) : Prop where
  top : (G \ F).Adj u r
  enter : (G \ F).Adj v a
  mid : (G \ F).Adj a b
  leave : (G \ F).Adj b s
  spoke : F.Adj r s
  first : Away x y a
  last : Away x y b
  inner : Away x y r
  outer : Away x y s
  bend : v ≠ b
  turn : a ≠ s

/-- The four final indices remember the last neighbour on each rail
and the two ends of the last spoke. The initial port z stays fixed. -/
inductive Strip (G F A : SimpleGraph V) (x y z : V) : V → V → V → V → Prop
  | start {b r s : V} : Cell G F x y x y z b r s → Strip G F A x y z x b r s
  | append {w d u v a b r s : V} : Strip G F A x y z w d u v →
      w ≠ r → d ≠ a → A.Reachable d a →
      Cell G F x y u v a b r s → Strip G F A x y z u b r s

variable [Fintype V] [DecidableRel G.Adj]

theorem alternate (g : Geometry G) (p : Partner G F H x y)
    (l : (G \ F).Adj u v) (r : (G \ F).Adj v w)
    (away : Away x y v) (ne : u ≠ w) : H.Adj v w ↔ ¬H.Adj u v := by
  constructor
  · exact fun a b => ne (p.second.unique b.symm a)
  intro h
  obtain ⟨i,f⟩ := p.first.hit v
  obtain ⟨j,t⟩ := p.second.hit v
  obtain ⟨k,_,_,all⟩ := last_neighbor g l.1.symm r.1 ne
  have ik : i = k := ((all i).mp (p.first.sub f)).resolve_left
    (fun e => l.2 (e ▸ f).symm) |>.resolve_right (fun e => r.2 (e ▸ f))
  rcases (all j).mp (p.second.sub t) with e|e|e
  · exact (h (e ▸ t).symm).elim
  · exact ((p.off_other f away.1 away.2).2 ((e.trans ik.symm) ▸ t)).elim
  exact e ▸ t

theorem Cell.phase (c : Cell G F x y u v a b r s)
    (g : Geometry G) (p : Partner G F H x y) :
    H.Adj b s ↔ H.Adj v a := by
  rw [alternate g p c.mid c.leave c.last c.turn,alternate g p c.enter c.mid c.first c.bend,
    not_not]

/-- At each step the two rail edges are in phase. The path to the
last port either uses both rail edges or takes the middle edge. -/
theorem Strip.propagate (l : Strip G F A x y z u b r s)
    (g : Geometry G) (p : Partner G F H x y) (inside : A ≤ G \ H) :
    (G \ H).Reachable y z ∧ (G \ H).Reachable x b ∧
    (G \ F).Adj u r ∧ (G \ F).Adj b s ∧ F.Adj r s ∧
    Away x y r ∧ Away x y s ∧ (H.Adj u r ↔ H.Adj b s) := by
  induction l with
  | @start b r s c =>
    have top := p.symm.off_arm c.top.1 c.inner.2
    have entry := p.rev.symm.off_arm c.enter.1 c.first.1
    have last : (G \ H).Adj b s := ⟨c.leave.1,fun t => entry.2 ((c.phase g p).mp t)⟩
    have link := p.off_other c.spoke c.inner.1 c.inner.2
    exact ⟨entry.reachable,(top.reachable.trans link.reachable).trans last.symm.reachable,
      c.top,c.leave,c.spoke,c.inner,c.outer,iff_of_false top.2 last.2⟩
  | @append w d u v a b r s _ wr da path c ih =>
    obtain ⟨beginning,previous,wu,dv,uv,au,av,phase⟩ := ih
    have sync : H.Adj u r ↔ H.Adj v a := by
      rw [alternate g p wu c.top au wr,alternate g p dv c.enter av da,phase]
    have same := sync.trans (c.phase g p).symm
    refine ⟨beginning,?_,c.top,c.leave,c.spoke,c.inner,c.outer,same⟩
    have step := previous.trans (path.mono inside)
    by_cases h : H.Adj v a
    · have mid : (G \ H).Adj a b := ⟨c.mid.1,fun t => (alternate g p c.enter c.mid
        c.first c.bend).mp t h⟩
      exact step.trans mid.reachable
    have rise := p.off_other uv au.1 au.2
    have across : (G \ H).Adj u r := ⟨c.top.1,fun t => h (sync.mp t)⟩
    have drop := p.off_other c.spoke c.inner.1 c.inner.2
    have leave : (G \ H).Adj b s := ⟨c.leave.1,fun t => h ((c.phase g p).mp t)⟩
    have early : (G \ H).Adj v a := ⟨c.enter.1,h⟩
    exact ((((step.trans early.symm.reachable).trans rise.symm.reachable).trans
      across.reachable).trans drop.reachable).trans leave.symm.reachable

theorem Strip.finish (l : Strip G F A x y z u b r s)
    (g : Geometry G) (p : Partner G F H x y) (inside : A ≤ G \ H)
    (back : A.Reachable z b) : (G \ H).Reachable x y := by
  obtain ⟨first,last,_⟩ := l.propagate g p inside
  exact last.trans (first.trans (back.mono inside)).symm

end
end FourColor.Augment.Local.Cap
