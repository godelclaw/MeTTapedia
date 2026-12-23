import MettapediaFourColor.LocalPortPivot

/-!
# All choices compatible with one fixed colour

At a surviving vertex, fixing the edge of one colour leaves only a swap
of the other two. Whether that swap is needed agrees at both ends of
every active edge. Thus each discrepancy can be removed by one whole
component exchange. This includes every phase on every spare cycle.
-/
namespace FourColor.Augment.Local.Port
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 8
variable {V : Type} {G F H K : SimpleGraph V} {x y i j u v r : V}
  {f h : Sym2 V → Ink} {a : Ink}

def FixedWalk (G : SimpleGraph V) (x y : V) (a : Ink) :=
  Relation.ReflTransGen (fun f h => ∃ r, Change G x y f h a r)

theorem FixedWalk.walk (w : FixedWalk G x y a f h) : Walk G x y f h := by
  induction w with
  | refl => exact .refl
  | tail _ step ih => exact ih.tail ⟨_,step⟩

theorem FixedWalk.fixed (o : Opened G x y f) (w : FixedWalk G x y a f h) :
    inkPair G f a = inkPair G h a := by
  induction w with
  | refl => rfl
  | tail w step ih =>
    obtain ⟨r,c⟩ := step
    exact ih.trans (c.fixed (preserved o (FixedWalk.walk w))).symm

def Disagree (G : SimpleGraph V) (x y : V) (f h : Sym2 V → Ink) (i : V) :=
  Interior x y i ∧ ∃ j, G.Adj i j ∧ f s(i,j) ≠ h s(i,j)

variable [Fintype V] [DecidableRel G.Adj]

theorem Disagree.swap (g : Geometry G) (o : Opened G x y f) (p : Opened G x y h)
    (nz : a ≠ 0) (same : inkPair G f a = inkPair G h a)
    (d : Disagree G x y f h i) (e : G.Adj i j) :
    exchangeInk a (f s(i,j)) = h s(i,j) := by
  have fix (k) (ik : G.Adj i k) : f s(i,k) = a ↔ h s(i,k) = a := by
    have q : (inkPair G f a).Adj i k ↔ (inkPair G h a).Adj i k := by rw [same]
    simpa [inkPair,ik,o.live d.1 ik,p.live d.1 ik] using q
  obtain ⟨hi,k,ik,ne⟩ := d
  have z : ∀ a b c u v : Ink, a ≠ 0 → b ≠ 0 → c ≠ 0 → u ≠ 0 → v ≠ 0 →
      (b = a ↔ c = a) → (u = a ↔ v = a) → b ≠ c →
      (b = u ↔ c = v) → exchangeInk a u = v := by decide +kernel
  refine z _ _ _ _ _ nz (o.live hi ik) (p.live hi ik) (o.live hi e) (p.live hi e)
    (fix k ik) (fix j e) ne ⟨?_,?_⟩
  · intro q
    rw [show k = j from Classical.byContradiction fun n => o.proper g hi ik e n q]
  intro q
  rw [show k = j from Classical.byContradiction fun n => p.proper g hi ik e n q]

theorem Disagree.spread (g : Geometry G) (o : Opened G x y f) (p : Opened G x y h)
    (nz : a ≠ 0) (same : inkPair G f a = inkPair G h a)
    (d : Disagree G x y f h r) (w : (strand G x y f a).Reachable r i) :
    Disagree G x y f h i := by
  rw [reachable_iff_reflTransGen] at w
  induction w with
  | refl => exact d
  | @tail j k _ e ih =>
    have t := ih.swap g o p nz same e.2.2.1
    rw [exchangeInk,ite_eq_right (not_or.mpr ⟨o.live e.1 e.2.2.1,e.2.2.2⟩)] at t
    refine ⟨e.2.1,j,e.2.2.1.symm,?_⟩
    rw [Sym2.eq_swap (a := k),← t]
    exact fun r => nz (add_left_cancel (r.symm.trans (add_zero _).symm))

attribute [local instance] Classical.propDecidable

private def pending (G : SimpleGraph V) (x y : V) (f h : Sym2 V → Ink) :=
  Finset.univ.filter (Disagree G x y f h)

theorem all_choices (g : Geometry G) (o : Opened G x y f) (p : Opened G x y h)
    (nz : a ≠ 0) (same : inkPair G f a = inkPair G h a) : FixedWalk G x y a f h := by
  induction f using WellFounded.induction (measure (fun f => (pending G x y f h).card)).wf with
  | _ f ih =>
    by_cases q : ∃ r, Disagree G x y f h r
    · obtain ⟨r,d⟩ := q
      let v := turn G x y f a r
      have c : Change G x y f v a r := turn_change o nz d.1
      have sub : pending G x y v h ⊂ pending G x y f h := by
        simp only [pending,Finset.ssubset_def,Finset.subset_iff,Finset.mem_filter,
          Finset.mem_univ,true_and]
        constructor
        · intro i b
          by_cases w : (strand G x y f a).Reachable r i
          · exact d.spread g o p nz same w
          obtain ⟨hi,j,e,t⟩ := b
          rw [c.read i hi j e,ite_eq_right w] at t
          exact ⟨hi,j,e,t⟩
        intro back
        obtain ⟨hi,j,e,t⟩ := back d
        rw [c.read r hi j e,ite_eq_left (.refl r),d.swap g o p nz same e] at t
        exact t rfl
      exact .head ⟨r,c⟩ (ih v (Finset.card_lt_card sub) (c.opened o) ((c.fixed o).trans same))
    -- Change leaves nonedges unconstrained. A cancelling pair allows
    -- an arbitrary choice of those values, even when all edges agree.
    obtain ⟨r,_,e,_,ne,_,_⟩ := arms g o.edge
    have c := turn_change o nz (show Interior x y r from ⟨e.ne.symm,ne.symm⟩)
    have b := c.undo o
    refine .head ⟨r,c⟩ (.single ⟨r,b.colour,b.start,(p.zero _ _ p.edge).mpr rfl,?_⟩)
    intro i hi j ij
    rw [← b.read i hi j ij]
    exact Eq.symm (Classical.byContradiction fun n => q ⟨i,hi,j,ij,n⟩)

theorem fixed_iff (g : Geometry G) (o : Opened G x y f) (p : Opened G x y h)
    (nz : a ≠ 0) : FixedWalk G x y a f h ↔ inkPair G f a = inkPair G h a :=
  ⟨FixedWalk.fixed o,all_choices g o p nz⟩

theorem partners_connected (g : Geometry G)
    (w : Partner G F H x y) (z : Partner G F K x y) :
    FixedWalk G x y (0,1) (duet F H) (duet F K) :=
  all_choices g (entry (w.flow g).toSingle) (entry (z.flow g).toSingle) (by decide)
    (w.first_track.trans z.first_track.symm)

theorem partners_lock (g : Geometry G)
    (w : Partner G F H x y) (z : Partner G F K x y) :
    Locked G x y (duet F H) ↔ Locked G x y (duet F K) :=
  lock_iff_of_walk (entry (w.flow g).toSingle) (partners_connected g w z).walk

end
end FourColor.Augment.Local.Port
