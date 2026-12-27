import MettapediaFourColor.LocalPortIslandOutside

/-!
# The local test for independent requests

Three different pins touching a length-two path of unpinned vertices
cannot all have the same colour if two of them are adjacent.
Everything outside then extends for every proper choice inside.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Islands
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Ring
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open LowFaces EndPiece
variable {V : Type} [Fintype V] {G : SimpleGraph V}
  {H : V → Prop} {x y z a b c : V} {t : V → Fin 3}

def Contacts (G : SimpleGraph V) (H : V → Prop) : Prop :=
  ∀ ⦃i j k v w l⦄, Triple G H i j k v w l → G.Adj i j ∨ G.Adj j k ∨ G.Adj i k

omit [Fintype V] in
theorem lift_triple (p : Triple (outside G H) H a b c x y z) : Triple G H a b c x y z :=
  ⟨p.first,p.second,p.third,p.ab,p.ac,p.bc,p.offX,p.offY,p.offZ,p.ends,
    p.xy.1,p.yz.1,p.xa.1,p.yb.1,p.zc.1⟩

theorem extended (s : Shape G H) (sm : Small G H) (q : EndPiece.Pins G H t)
    (test : ∀ ⦃i j k v w l⦄, Triple G H i j k v w l → t i = t j → t j ≠ t k) :
    EndPiece.Extends G H t := by
  apply (transport q).mp
  have p : EndPiece.Pins (outside G H) H t :=
    ⟨fun _ _ i j e => q.valid i j e.1,fun _ _ i j e => q.reads i j e.1⟩
  exact fill_pins (low_degree sm) (clear s) p (fun _ _ _ _ _ _ a => test (lift_triple a))

omit [Fintype V] in
theorem select_names (s : Shape G H)
    (proper : ∀ ⦃i j⦄, H i → H j → G.Adj i j → t i ≠ t j) :
    ∃ r, EndPiece.Pins G H r ∧ ∀ i, H i → r i = t i := by
  let r := fun v => if h : ¬ H v ∧ Next G H v then t h.2.choose else t v
  have fixed (v) (m : H v) : r v = t v := by
    simp [r,m]
  refine ⟨r,⟨?_,?_⟩,fixed⟩
  · intro i j mi mj e
    rw [fixed i mi,fixed j mj]
    exact proper mi mj e
  intro i j mi mj e
  have condition : ¬ H i ∧ Next G H i := ⟨mi,j,mj,e⟩
  rw [fixed j mj]
  dsimp only [r]
  rw [dite_eq_left condition]
  exact congrArg t (s.unique mi condition.2.choose_spec.1 mj condition.2.choose_spec.2 e)

theorem any_colours (s : Shape G H) (sm : Small G H) (window : Contacts G H)
    (proper : ∀ ⦃i j⦄, H i → H j → G.Adj i j → t i ≠ t j) :
    EndPiece.Extends G H t := by
  obtain ⟨r,p,f⟩ := select_names s proper
  have play : EndPiece.Extends G H r := by
    apply extended s sm p
    intro i j k v w l u d e
    rcases window u with a|a|a
    · exact p.valid u.first u.second a d
    · exact p.valid u.second u.third a e
    exact p.valid u.first u.third a (d.trans e)
  obtain ⟨q,m⟩ := play
  exact ⟨q,fun i h => (m i h).trans (f i h)⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Islands
