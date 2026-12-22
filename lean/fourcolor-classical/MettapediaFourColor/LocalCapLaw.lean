import MettapediaFourColor.LocalCapInterval

/-!
# Exchange on a cap with a pentagonal gap

The cap is given by its two marked cycles, spokes, and the order of its
exterior ports. A single port belongs to a pentagonal gap and consecutive
first and last ports to a hexagonal one. The exterior pairing may be
arbitrary subject to noncrossing. No partner with a successful return
is part of the input.
-/
namespace FourColor.Augment.Local.Cap
open SimpleGraph Mettapedia.GraphTheory.FourColor Belt
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} {G F H A : SimpleGraph V} {x y u v a b r s : V}

/-- One pentagonal gap and the first port beyond it. The orientation
can be reversed when the single port comes second. -/
structure Corner (G F : SimpleGraph V) (x y r s a b : V) : Prop where
  top : (G \ F).Adj x r
  spoke : F.Adj r s
  enter : (G \ F).Adj y a
  leave : (G \ F).Adj a s
  next : G.Adj s b
  first : Away x y a
  inner : Away x y r
  bend : y ≠ s
  distinct : a ≠ b

def Tip (G F : SimpleGraph V) (x y a b : V) :=
  ∃ u v r s, Link G F x y u v ∧ Corner G F u v r s a b

/-- Position i of a double gap starts at spoke X i, Y i and the
next spoke has index i + 2. The cut is before the first single gap.
All incidence and non-repetition tests are independent of H. -/
structure Rim (G F : SimpleGraph V) (x y : V)
    (t : Ports) (z X Y : ℕ → V) : Prop where
  spoke : ∀ i, i < t.n → t.tag i = .first → Link G F x y (X i) (Y i)
  gap : ∀ i j, i ≤ j → j + 1 < t.n → t.tag i = .first → t.tag j = .first →
    Cell G F (X i) (Y i) (X j) (Y j) (z j) (z (j + 1)) (X (j + 2)) (Y (j + 2))
  turn : ∀ j, j + 3 < t.n → t.tag j = .first → t.tag (j + 2) = .first →
    X j ≠ X (j + 4) ∧ z (j + 1) ≠ z (j + 2)
  small : ∀ i, i + 1 < t.n → t.tag i = .single ∨ t.tag (i + 1) = .single →
    Tip G F x y (z i) (z (i + 1)) ∨ Tip G F x y (z (i + 1)) (z i)

variable {t : Ports} {z X Y : ℕ → V} {i j : ℕ}

/-- Work in the one given exterior even as more cells are appended. -/
private theorem extend (rim : Rim G F x y t z X Y)
    (m : t.Matching A z) (q : t.Shortest A z i j) (fi : t.tag i = .first)
    {k : ℕ} (l : i ≤ k) (fk : t.tag k = .first) (h : k + 1 ≤ j)
    (strip : Strip G F A (X i) (Y i) (z i) (X k) (z (k + 1)) (X (k + 2)) (Y (k + 2))) :
    ∃ u r s, Strip G F A (X i) (Y i) (z i) u (z j) r s := by
  rcases eq_or_lt_of_le h with e|lt
  · rw [← e]
    exact ⟨_,_,_,strip⟩
  obtain ⟨a,b,c⟩ := q.next m l fk lt
  have n := q.top
  have d : k + 3 ≤ j := by omega
  obtain ⟨w,v⟩ := rim.turn k (by omega) fk b
  have cell := rim.gap i (k + 2) (by omega) (by omega) fi b
  exact extend rim m q fi (k := k + 2) (by omega) b d (.append strip w v c cell)
termination_by j-k

variable [Fintype V] [DecidableRel G.Adj]

theorem Corner.finish (q : Corner G F x y r s a b)
    (g : Geometry G) (p : Partner G F H x y) (join : (G \ H).Reachable a b) :
    (G \ H).Reachable x y := by
  have enter := p.rev.symm.off_arm q.enter.1 q.first.1
  have leave := (alternate g p q.enter q.leave q.first q.bend).mpr enter.2
  have next : (G \ H).Adj s b := ⟨q.next,fun e => q.distinct (p.second.unique leave.symm e)⟩
  have top := p.symm.off_arm q.top.1 q.inner.2
  have spoke := p.off_other q.spoke q.inner.1 q.inner.2
  exact ((top.reachable.trans spoke.reachable).trans next.reachable).trans
    (enter.reachable.trans join).symm

theorem Tip.finish (tip : Tip G F x y a b) (g : Geometry G)
    (p : Partner G F H x y) (apart : ¬(G \ F).Reachable x y)
    (wire : (exterior G F H x y).Reachable a b) : Success G F := by
  obtain ⟨u,v,r,s,e,c⟩ := tip
  obtain ⟨K,h,kept⟩ := retain p apart ((p.sites g apart).mpr e)
  exact ⟨u,v,K,h,.step h (.here (c.finish g h (wire.mono kept)))⟩

/-- Any noncrossing exterior pairing suffices. The construction picks
the spoke from this pairing, without changing any exterior phase. -/
theorem Rim.exchange (rim : Rim G F x y t z X Y)
    (g : Geometry G) (p : Partner G F H x y)
    (m : t.Matching (exterior G F H x y) z) : Success G F := by
  by_cases path : (G \ F).Reachable x y
  · exact ⟨x,y,H,p,.here path⟩
  obtain ⟨i,j,q⟩ := m.shortest
  have lt := q.lt
  have top := q.top
  by_cases a : t.tag i = .first
  · have c := rim.gap i i le_rfl (by omega) a a
    obtain ⟨u,r,s,l⟩ := extend rim m q a le_rfl a (by omega) (.start c)
    obtain ⟨K,h,kept⟩ := retain p path ((p.sites g path).mpr (rim.spoke i (by omega) a))
    exact ⟨_,_,K,h,.step h (.here (l.finish g h kept q.link))⟩
  have e : j = i + 1 := by
    by_contra h
    exact a (q.start m (by omega))
  subst j
  have small : t.tag i = .single ∨ t.tag (i + 1) = .single := by
    by_contra! h
    have ne := mt (t.tile i top).mpr a
    apply q.useful
    exact ⟨rfl,by cases e : t.tag i <;> simp_all,by cases e : t.tag (i + 1) <;> simp_all⟩
  rcases rim.small i top small with v|v
  · exact v.finish g p path q.link
  exact v.finish g p path q.link.symm

end
end FourColor.Augment.Local.Cap
