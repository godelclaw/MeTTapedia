import MettapediaFourColor.LocalFourPort

/-!
# A reversible exchange at the four ports

The active colours are the two nonzero colours different from the fixed
colour. Each exchange uses the entire active component of its starting
vertex, including every active dangling edge at that component.
-/
namespace FourColor.Augment.Local.Port
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} {G : SimpleGraph V} {x y i j u v r : V}
  {f h : Sym2 V → Ink} {a : Ink}

def turn (G : SimpleGraph V) (x y : V) (f : Sym2 V → Ink) (a : Ink) (r : V) (e : Sym2 V) :=
  if ∃ v ∈ e, Interior x y v ∧ (strand G x y f a).Reachable r v
  then exchangeInk a (f e) else f e

theorem turn_change (o : Opened G x y f) (nz : a ≠ 0) (hr : Interior x y r) :
    Change G x y f (turn G x y f a r) a r := by
  refine ⟨nz,hr,?_,?_⟩
  · simp [turn, (o.zero x y o.edge).mpr rfl,exchangeInk]
  intro i hi j ij
  by_cases t : (strand G x y f a).Reachable r i
  · have m : ∃ v ∈ s(i,j), Interior x y v ∧ (strand G x y f a).Reachable r v :=
      ⟨_,Sym2.mem_mk_left _ _,hi,t⟩
    rw [turn,ite_eq_left m,ite_eq_left t]
  rw [ite_eq_right t,turn]
  split
  next b =>
    obtain ⟨v,m,hv,w⟩ := b
    rcases Sym2.mem_iff.mp m with rfl|rfl
    · exact (t w).elim
    by_contra no
    have e : (strand G x y f a).Adj i v :=
      ⟨hi,hv,ij,fun z => no (by simp [exchangeInk,z])⟩
    exact t (w.trans e.symm.reachable)
  rfl

theorem Change.same_strand (c : Change G x y f h a r) :
    strand G x y h a = strand G x y f a := by
  ext i j
  change (_ ∧ _ ∧ _ ∧ h s(i,j) ≠ a) ↔ (_ ∧ _ ∧ _ ∧ f s(i,j) ≠ a)
  by_cases b : Interior x y i
  · by_cases d : G.Adj i j
    · rw [c.read i b j d]
      split
      · rw [(show ∀ a z : Ink, exchangeInk a z ≠ a ↔ z ≠ a by decide +kernel) a (f s(i,j))]
      rfl
    simp [d]
  simp [b]

theorem Change.undo (c : Change G x y f h a r) (o : Opened G x y f) :
    Change G x y h f a r := by
  refine ⟨c.colour,c.start,(o.zero _ _ o.edge).mpr rfl,?_⟩
  intro i hi j ij
  rw [c.same_strand,c.read i hi j ij]
  split
  · exact (show ∀ a b : Ink, b = exchangeInk a (exchangeInk a b) by decide +kernel) _ _
  rfl

theorem reverse (o : Opened G x y f) (w : Walk G x y f h) : Walk G x y h f := by
  induction w with
  | refl => exact .refl
  | tail before step ih =>
    obtain ⟨a,r,c⟩ := step
    exact .head ⟨a,r,c.undo (preserved o before)⟩ ih

theorem Change.arm (c : Change G x y f h a r) (xu : G.Adj x u) (yu : y ≠ u) :
    h s(x,u) = if (strand G x y f a).Reachable r u
      then exchangeInk a (f s(x,u)) else f s(x,u) := by
  rw [Sym2.eq_swap (a := x),c.read u ⟨xu.ne.symm,yu.symm⟩ x xu.symm]

variable [Fintype V] [DecidableRel G.Adj] [DecidableEq V]

theorem Opened.fill_unique (o : Opened G x y f) (g : Geometry G)
    (b : Boundary G h 0) (same : ∀ i j, G.Adj i j → s(i, j) ≠ s(x, y) → h s(i, j) = f s(i, j)) :
    h s(x,y) = amount G f x := by
  obtain ⟨u,v,xu,xv,yu,yv,uv⟩ := arms g o.edge
  have t := (ink_zero _ _).mp (b x y u v o.edge xu xv yu yv uv)
  rw [same _ _ xu (by simpa [o.edge.ne] using yu.symm),
      same _ _ xv (by simpa [o.edge.ne] using yv.symm)] at t
  rw [t,amount_at g o.edge xu xv yu yv uv,(o.zero _ _ o.edge).mpr rfl,zero_add]

end
end FourColor.Augment.Local.Port
