import MettapediaFourColor.LocalPortBridgeRows

/-!
# Eight distinct boundary positions

Three positions see h, three see j. The other two cannot coincide,
since the resulting four-cycle through h and both fives has no chord.
-/
namespace FourColor.Augment.Local.Port.Dual.PlanarCuts.Bridge
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord Moment
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {V : Type} {G : SimpleGraph V} {R : Data G}
  {h j x y : V} {z : Fin 8 → V}
namespace Rows

variable [G.LocallyFinite] (f : Rows R h j x y z) (geo : WheelGeometricDomain.Data R)
include f geo

theorem separate : ¬ G.Adj x y := f.hub.no_chord geo 0 2 (by decide) (by decide)

theorem far (i : Fin 8) : ¬inside h j x y (z i) := by
  have a (k : Fin 6) (u : k ≠ 0) (v : k ≠ 1) (w : k ≠ 2) :
      ¬inside h j x y (rowH j x y z k) := by
    rintro (e|e|e|e)
    exacts [(f.hub.spoke k).symm.ne e,v (@f.hub.dist k 1 e),
      u (@f.hub.dist k 0 e),w (@f.hub.dist k 2 e)]
  have b (k : Fin 6) (u : k ≠ 0) (v : k ≠ 1) (w : k ≠ 2) :
      ¬inside h j x y (rowJ h x y z k) := by
    rintro (e|e|e|e)
    exacts [v (@f.mate.dist k 1 e),(f.mate.spoke k).symm.ne e,
      w (@f.mate.dist k 2 e),u (@f.mate.dist k 0 e)]
  have ax : ¬inside h j x y (z 3) := by
    have e : G.Adj x (z 3) := f.top.spoke 3
    rintro (r|r|r|r)
    · exact (by decide : (3 : Fin 5) ≠ 1) (@f.top.dist 3 1 r)
    · exact (by decide : (3 : Fin 5) ≠ 0) (@f.top.dist 3 0 r)
    · exact e.symm.ne r
    · exact f.separate geo (r ▸ e)
  have by' : ¬inside h j x y (z 7) := by
    have e : G.Adj y (z 7) := f.bottom.spoke 3
    rintro (r|r|r|r)
    · exact (by decide : (3 : Fin 5) ≠ 0) (@f.bottom.dist 3 0 r)
    · exact (by decide : (3 : Fin 5) ≠ 1) (@f.bottom.dist 3 1 r)
    · exact f.separate geo (r ▸ e.symm)
    · exact e.symm.ne r
  fin_cases i
  exacts [a 3 (by decide) (by decide) (by decide),a 4 (by decide) (by decide) (by decide),
    a 5 (by decide) (by decide) (by decide),ax,b 3 (by decide) (by decide) (by decide),
    b 4 (by decide) (by decide) (by decide),b 5 (by decide) (by decide) (by decide),by']

private theorem at_h (i : Fin 8) : G.Adj h (z i) →
    ∃ k : Fin 6, rowH j x y z k = z i ∧ i.val + 3 = k.val := by
  intro adj
  fin_cases i
  · exact ⟨3,rfl,rfl⟩
  · exact ⟨4,rfl,rfl⟩
  · exact ⟨5,rfl,rfl⟩
  · exact (f.top.no_chord geo 1 3 (by decide) (by decide) adj).elim
  · exact (f.mate.no_chord geo 1 3 (by decide) (by decide) adj).elim
  · exact (f.mate.no_chord geo 1 4 (by decide) (by decide) adj).elim
  · exact (f.mate.no_chord geo 1 5 (by decide) (by decide) adj).elim
  · exact (f.bottom.no_chord geo 0 3 (by decide) (by decide) adj).elim

private theorem at_j (i : Fin 8) : G.Adj j (z i) →
    ∃ k : Fin 6, rowJ h x y z k = z i ∧ i.val = k.val + 1 := by
  intro adj
  fin_cases i
  · exact (f.hub.no_chord geo 1 3 (by decide) (by decide) adj).elim
  · exact (f.hub.no_chord geo 1 4 (by decide) (by decide) adj).elim
  · exact (f.hub.no_chord geo 1 5 (by decide) (by decide) adj).elim
  · exact (f.top.no_chord geo 0 3 (by decide) (by decide) adj).elim
  · exact ⟨3,rfl,rfl⟩
  · exact ⟨4,rfl,rfl⟩
  · exact ⟨5,rfl,rfl⟩
  · exact (f.bottom.no_chord geo 1 3 (by decide) (by decide) adj).elim

theorem distinct : Function.Injective z := by
  intro r s e
  by_cases a : G.Adj h (z r)
  · obtain ⟨k,c,u⟩ := f.at_h geo r a
    obtain ⟨l,d,v⟩ := f.at_h geo s (e ▸ a)
    have := f.hub.dist (c.trans (e.trans d.symm))
    omega
  by_cases b : G.Adj j (z r)
  · obtain ⟨k,c,u⟩ := f.at_j geo r b
    obtain ⟨l,d,v⟩ := f.at_j geo s (e ▸ b)
    have := f.mate.dist (c.trans (e.trans d.symm))
    omega
  have rest (i : Fin 8) (u : ¬ G.Adj h (z i)) (v : ¬ G.Adj j (z i)) :
      i = 3 ∨ i = 7 := by
    fin_cases i
    exacts [(u (f.hub.spoke 3)).elim,(u (f.hub.spoke 4)).elim,(u (f.hub.spoke 5)).elim,
      .inl rfl,(v (f.mate.spoke 3)).elim,(v (f.mate.spoke 4)).elim,
      (v (f.mate.spoke 5)).elim,.inr rfl]
  have ne : z 3 ≠ z 7 := by
    intro eq
    have far : h ≠ z 3 := fun t => f.far geo 3 (.inl t.symm)
    have xy : x ≠ y := f.hub.dist.ne (by decide : (0 : Fin 6) ≠ 2)
    have tip : G.Adj y (z 3) := eq.symm ▸ (show G.Adj y (z 7) from f.bottom.spoke 3)
    have chord := geo.four_cycle_chord h x (z 3) y (f.hub.spoke 0) (f.top.spoke 3)
      tip.symm (f.hub.spoke 2).symm far xy
    exact chord.elim (f.top.no_chord geo 1 3 (by decide) (by decide)) (f.separate geo)
  rcases rest r a b with rfl|rfl <;>
    rcases rest s (e ▸ a) (e ▸ b) with rfl|rfl <;> first | rfl | exact (ne e).elim |
      exact (ne e.symm).elim

end Rows
end
end FourColor.Augment.Local.Port.Dual.PlanarCuts.Bridge
