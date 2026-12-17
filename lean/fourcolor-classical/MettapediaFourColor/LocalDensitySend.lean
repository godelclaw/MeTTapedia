import MettapediaFourColor.LocalDensityTurn

/-!
# Where to send one unit of excess

The only possible excess occurs at a free site with two arms.
Its remaining neighbour is free and can receive this unit. The
subtle case is a receiver itself next to an arm. The far end of
that arm determines the unique possible sender.
-/
namespace FourColor.Augment.Local.Density
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} {G : SimpleGraph V} {p q : V → F2} {x y z v w r s t : V}

theorem Fork.rev (h : Fork G p x y z v) (k : Arm G p z w) :
    Fork G p x z y w := ⟨h.free,h.r,h.l,h.ne.symm,k,h.arm.left⟩

theorem Fork.end_sign (h : Fork G p x y z v) : p x = p v :=
  eq2 (off h.l h.free) h.arm.apart

theorem Fork.fixed {a : V} (h : Fork G p x y z v) (n : a ≠ x) (m : a ≠ v)
    (u : p a = p x) : fan p x y z v a = p a := by
  have ay : a ≠ y := fun e => off h.l h.free (u.symm.trans (congrArg p e))
  have az : a ≠ z := fun e => off h.r h.free (u.symm.trans (congrArg p e))
  rw [fan,turn_off _ m,turn_off _ az,turn_off _ ay,turn_off _ n]

variable [Fintype V] [DecidableRel G.Adj]

theorem Fork.close (g : Geometry G) (u : Peak G p)
    (h : Fork G p x y z v) (k : Arm G p z w) : (req G p).Adj v w := by
  let f := h.rev k
  have wv : w ≠ v := fun e => h.avoid g (e ▸ k.edge)
  have ws := h.fixed f.xv.symm wv f.end_sign.symm
  have zw : (req G (fan p x y z v)).Adj z w := by
    refine ⟨k.edge,?_⟩
    rw [ws,fan,turn_off _ (h.zv g)]
    apply eq2 (turn_ne _ _)
    rw [turn_off _ h.ne.symm,turn_off _ h.r.ne.symm]
    exact k.apart
  obtain ⟨a,e⟩ := k.right
  by_cases av : a = v
  · exact av ▸ e.symm
  have ax : a ≠ x := fun b => h.free _ (b ▸ e.symm)
  have as' := h.fixed ax av (e.2.symm.trans f.end_sign.symm)
  have wa : (req G (fan p x y z v)).Adj w a := ⟨e.1,by rw [ws,as',e.2]⟩
  have za := ((h.peak g u).stable g).unique zw.symm wa
  exact (k.apart (by rw [za,e.2])).elim

theorem Fork.third_edge (g : Geometry G) (h : Fork G p x y z v)
    (a : G.Adj x r) (b : r ≠ y) (c : r ≠ z) :
    (req G (fan p x y z v)).Adj r x := by
  have rv : r ≠ v := fun e => g.triangle h.l h.arm.edge (e ▸ a.symm)
  refine ⟨a.symm,?_⟩
  rw [fan,turn_off _ rv,turn_off _ h.xv,turn_off _ c,turn_off _ h.r.ne,
    turn_off _ b,turn_off _ h.l.ne,turn_off _ a.ne.symm]
  exact eq2 (off a h.free).symm (turn_ne p x).symm

theorem Fork.keeps (g : Geometry G) (u : Peak G p)
    (h : Fork G p x y z v) (k : Arm G p z w)
    (a : G.Adj x r) (b : r ≠ y) (c : r ≠ z)
    (l : G.Adj r s) (i : busy G p s) : busy G (fan p x y z v) s := by
  have sig := eq2 (off a h.free) (off l (h.third g u a b c))
  have sx : s ≠ x := fun e => clear.mp h.free (e ▸ i)
  have sv : s ≠ v := fun e => b (g.square h.l h.arm.edge (e ▸ l.symm) a.symm h.xv).symm
  have sw : s ≠ w := fun e => c (g.square h.r k.edge (e ▸ l.symm) a.symm (h.rev k).xv).symm
  obtain ⟨j,e⟩ := i
  have jx : j ≠ x := fun n => h.free _ (n ▸ e.symm)
  have jv : j ≠ v := fun n => sw ((u.stable g).unique (n ▸ e.symm) (h.close g u k))
  exact ⟨j,e.1,by rw [h.fixed sx sv sig.symm,h.fixed jx jv (e.2.symm.trans sig.symm),e.2]⟩

theorem Arm.exit (g : Geometry G) (e : Arm G p y v)
    (l : G.Adj y x) (a : Free (req G p) x)
    (m : G.Adj y r) (b : Free (req G p) r) : x = r := by
  obtain ⟨z,k⟩ := e.left
  have vz : v ≠ z := fun t => e.apart (t.symm ▸ k.2)
  obtain ⟨_,_,_,row⟩ := last_neighbor g e.edge k.1 vz
  rcases (row _).mp l with rfl|rfl|rfl
  · exact (clear.mp a e.right).elim
  · rcases (row _).mp m with rfl|rfl|rfl
    · exact (clear.mp b e.right).elim
    · rfl
    exact (b _ k.symm).elim
  exact (a _ k.symm).elim

end
end FourColor.Augment.Local.Density
