import MettapediaFourColor.LocalPortFiveMove

/-!
# Moving one unfilled pentagon and keeping every other restoration

At a five with two selected pentagons the destination is prescribed.
At a six with three the destination can be one of the other two.
Only one pentagon can remain unfilled there.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Pentads
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap EvenWheelBoundaryReading
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {W : Type} {G : SimpleGraph W} {R : Data G}
  {t s u : Finset W} {h x y : W} {p q r : W → Ink}

variable [Finite W] [DecidableEq W]

variable [G.LocallyFinite]

theorem Best.jump (b : Best G s p (insert x u) q) (out : x ∉ u)
    (d : Triple.Atlas R) (five : ∀ j ∈ s, G.degree j = 5)
    (low : G.degree h ≤ 6) (e : G.Adj h x) (c : Finset W)
    (ne : x ∉ c) (inc : c ⊆ s) (edges : ∀ i ∈ c, G.Adj h i) (many : G.degree h ≤ c.card + 4) :
    ∃ y ∈ c, y ∉ u ∧ ∃ r, Vertex.Route (erase G (· ∈ s)) q r ∧ Best G s p (insert y u) r := by
  let a := insert x u ∪ c
  have asub : a ⊆ s := Finset.union_subset b.sub inc
  have into : insert x c ⊆ near G h a := by
    intro i hi
    apply Finset.mem_filter.mpr
    rcases Finset.mem_insert.mp hi with rfl|m
    · exact ⟨Finset.mem_union.mpr (.inl (Finset.mem_insert_self _ _)),e⟩
    exact ⟨Finset.mem_union.mpr (.inr m),edges _ m⟩
  have many' : G.degree h ≤ holesAt G a h + 3 := by
    change G.degree h ≤ (near G h a).card + 3
    have := Finset.card_le_card into
    rw [Finset.card_insert_of_notMem ne] at this
    omega
  by_cases side : ∃ y ∈ c, G.Adj x y
  · obtain ⟨y,m,xy⟩ := side
    exact ⟨y,m,b.forward out d (five x (b.sub (Finset.mem_insert_self _ _))) xy (inc m)⟩
  have away (i : W) (mi : i ∈ a) : ¬ G.Adj x i := by
    rcases Finset.mem_union.mp mi with m|m
    · exact b.clear d (Finset.mem_insert_self _ _) (five x (b.sub (Finset.mem_insert_self _ _))) m
    exact fun e => side ⟨i,m,e⟩
  have ia : insert x u ⊆ a := Finset.subset_union_left
  obtain ⟨w,step,good⟩ := (b.rebase ia asub).pass d
    (fun j m => five j (b.sub m)) away (Finset.mem_insert_self _ _) e many'
  have sub : (insert x u ∪ near G h a).erase x ⊆ u ∪ c := by
    intro i mi
    obtain ⟨ix,m⟩ := Finset.mem_erase.mp mi
    have ma : i ∈ a := (Finset.union_subset ia (Finset.filter_subset _ _)) m
    exact Finset.mem_union.mpr ((Finset.mem_union.mp ma).imp_left fun l =>
      (Finset.mem_insert.mp l).resolve_left ix)
  have incl : u ∪ c ⊆ s :=
    Finset.union_subset ((Finset.subset_insert _ _).trans b.sub) inc
  have ok := reopen sub good
  obtain ⟨v,r,l⟩ := best ok
  have route := (reopen_route asub (reopen ia b.ok) step).trans (reopen_route incl ok l.reach)
  have least := b.least _ (l.sub.trans incl) _ (b.reach.trans route) l.ok
  rw [Finset.card_insert_of_notMem out] at least
  have touch : ∃ y ∈ c, y ∈ v := by
    by_contra! no
    have vu : v ⊆ u := fun i mi =>
      (Finset.mem_union.mp (l.sub mi)).resolve_right fun m => no i m mi
    exact (Nat.not_succ_le_self _) (least.trans (Finset.card_le_card vu))
  obtain ⟨y,my,vy⟩ := touch
  have ny : y ∉ u := by
    intro m
    have ft := fun v hv => five v (b.sub hv)
    have xy := (b.rebase (Finset.Subset.refl _) b.sub).separated_low d ft
      (b.separate_at_minimum d ft) (Finset.mem_insert_self _ _)
      (Finset.mem_insert_of_mem m) e (edges y my) low
    exact ne (xy.symm ▸ my)
  have eq : v = insert y u := by
    apply Finset.eq_of_subset_of_card_le
    · intro i mi
      apply Finset.mem_insert.mpr
      rcases Finset.mem_union.mp (l.sub mi) with m|m
      · exact .inr m
      have fv := fun v hv => five v (incl (l.sub hv))
      exact .inl ((l.rebase (Finset.Subset.refl _) l.sub).separated_low d fv
        (l.separate_at_minimum d fv) mi vy (edges _ m) (edges _ my) low)
    rwa [Finset.card_insert_of_notMem ny]
  subst v
  refine ⟨y,my,ny,r,route,l.sub.trans incl,b.reach.trans route,l.ok,?_⟩
  intro w mw z step' ok'
  rw [Finset.card_insert_of_notMem ny,← Finset.card_insert_of_notMem out]
  exact b.least _ mw z step' ok'

end
end FourColor.Augment.Local.Port.Dual.Moment.Pentads
