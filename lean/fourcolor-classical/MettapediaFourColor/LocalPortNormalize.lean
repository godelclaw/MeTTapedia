import MettapediaFourColor.LocalPortPairing

/-!
# Changing one pair of arms

In a locked class put any prescribed nonzero colour on the two left
ports with at most one exchange. Every right port and every incidence
outside the selected path keeps its colour. Switching the same path
back reverses the construction.
-/
namespace FourColor.Augment.Local.Port
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {x y u v w i j : V} {f h : Sym2 V → Ink} {a b : Ink}

omit [DecidableRel G.Adj] in
theorem Change.right (c : Change G x y f h a u) (yw : G.Adj y w) (xw : x ≠ w) :
    h s(y,w) = if (strand G x y f a).Reachable u w
      then exchangeInk a (f s(y,w)) else f s(y,w) := by
  rw [Sym2.eq_swap (a := y),c.read w ⟨xw.symm,yw.ne.symm⟩ y yw.symm]
  split <;> rfl

theorem Change.pair (g : Geometry G) (s : Single G x y f) (c : Change G x y f h a u)
    (xu : G.Adj x u) (xv : G.Adj x v) (yu : y ≠ u) (yv : y ≠ v) (uv : u ≠ v)
    (active : f s(x, u) ≠ a) (back : (strand G x y f a).Reachable u v) :
    (∀ i, G.Adj x i → i ≠ y → h s(x,i) = exchangeInk a (f s(x,u))) ∧
    (∀ i, G.Adj y i → i ≠ x → h s(y,i) = f s(y,i)) := by
  have eq := s.same g xu yu.symm xv yv.symm
  constructor
  · intro i e n
    rw [c.arm e n.symm,← s.same g xu yu.symm e n]
    apply ite_eq_left
    rcases (list_three g s.edge xu xv yu yv uv i e).resolve_left n with rfl|rfl
    · exact .refl _
    exact back
  intro i e n
  rw [c.right e n.symm]
  by_cases t : f s(y,i) = a
  · simp [t,exchangeInk]
  exact ite_eq_right (return_disjoint (entry s) g c.colour xu xv e yu yv n.symm uv
    active (eq.symm.trans_ne active) t back)

theorem Locked.exchange (k : Locked G x y f) (g : Geometry G)
    (xu : G.Adj x u) (yu : y ≠ u) (bz : b ≠ 0) (diff : f s(x, u) ≠ b) :
    ∃ h, Change G x y f h (f s(x,u) + b) u ∧ Change G x y h f (f s(x,u) + b) u ∧
      Locked G x y h ∧ (∀ i, G.Adj x i → i ≠ y → h s(x,i) = b) ∧
      ∀ i, G.Adj y i → i ≠ x → h s(y,i) = f s(y,i) := by
  have s := k.single
  have az := mt (ink_zero _ _).mp diff
  have act : f s(x,u) ≠ f s(x,u) + b := fun t => bz (add_left_cancel (by rw [← t, add_zero]))
  obtain ⟨v,vy,vu,all⟩ := last_neighbor g s.edge xu yu
  have xv := (all v).mpr (.inr (.inl rfl))
  have r := k.returns g xu xv yu vy.symm vu.symm _ az act
  have c := turn_change (entry s) az (show Interior x y u from ⟨xu.ne.symm,yu.symm⟩)
  obtain ⟨left,right⟩ := c.pair g s xu xv yu vy.symm vu.symm act r
  refine ⟨_,c,c.undo (entry s),k.along (.single ⟨_,_,c⟩),?_,right⟩
  intro i e n
  rw [left i e n,exchangeInk,ite_eq_right (not_or.mpr ⟨s.arm xu yu.symm,act⟩),
    ← add_assoc,ink_twice,zero_add]

theorem Locked.normalize (k : Locked G x y f) (g : Geometry G) :
    ∃ h b, (h = f ∨ Move G x y f h) ∧ EqualArms G x y h b ∧ Locked G x y h := by
  have s := k.single
  obtain ⟨u,_,xu,_,yu,_,_⟩ := arms g s.edge
  obtain ⟨v,_,yv,_,xv,_,_⟩ := arms g s.edge.symm
  have z := s.swap.arm yv xv.symm
  have right (i) (e : G.Adj y i) (n : i ≠ x) := s.swap.same g e n yv xv.symm
  by_cases d : f s(x,u) = f s(y,v)
  · exact ⟨f,_,.inl rfl,⟨s,z,fun i e n => (s.same g e n xu yu.symm).trans d,right⟩,k⟩
  obtain ⟨h,c,_,l,a,b⟩ := k.exchange g xu yu z d
  exact ⟨h,_,.inr ⟨_,_,c⟩,⟨l.single,z,a,fun i e n => (b i e n).trans (right i e n)⟩,l⟩

end
end FourColor.Augment.Local.Port
