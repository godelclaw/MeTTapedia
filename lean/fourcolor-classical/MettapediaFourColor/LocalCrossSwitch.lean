import MettapediaFourColor.LocalCrossPair

/-!
# The two openings are separated by one actual Kempe step

The switched component consists of diamond vertex 5, the upper left
rail and all sites in the even part of the upper row.
-/
namespace FourColor.Augment.Local.Port.Door.Twins
open SimpleGraph
set_option backward.isDefEq.respectTransparency false
open Node Place
noncomputable section
variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
  {s o t : V} {u z : W} {p q r : Field (Place V) (Place W)}

attribute [local instance] Classical.propDecidable

theorem flip_of {K : SimpleGraph V} {l n : V → Ink} {x : V} {a : Ink}
    (ok : Vertex.Proper K n) (nz : a ≠ 0) (change : n x = l x + a)
    (side : ∀ i, n i ≠ l i → n i = l i + a ∧ (Vertex.chains K l a).Reachable x i) :
    Vertex.Step K l n := by
  refine ⟨a,nz,x,?_⟩
  funext i
  rw [Vertex.flip]
  split
  next h =>
    rw [reachable_iff_reflTransGen] at h
    induction h with
    | refl => exact change
    | tail _ g ih =>
      have d := (show ∀ x y b : Ink, x + y = b → y = x + b by decide) _ _ _ g.2
      exact (side _ (fun k => ok g.1 (ih.trans (d.symm.trans k.symm)))).1
  next h => exact Classical.byContradiction fun k => h (side _ k).2

abbrev body (G : SimpleGraph V) (s t : V) (H : SimpleGraph W) (u z : W) :=
  graph (band_net G s t) (band_net H u z)

theorem bridge (i : V) : (body G s t H u z).Adj (up left) (up (peg i)) := by
  refine ⟨by simp,.inl (.inl (.inr ?_))⟩
  exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨i,.inl rfl⟩))

theorem connector : (body G s t H u z).Adj (up (peg s)) (axis 5) := by
  refine ⟨by simp,.inl (.inl (.inr ?_))⟩
  exact .inl (.inl (.inl (.inl (.inr rfl))))

theorem linked {K : SimpleGraph V} {P Q : V → Ink} (ok : Vertex.Proper K Q)
    {A B : Ink} (diff : A ≠ B) {x y w : V} (tx : P x = A) (ty : P y = B) (tw : P w = A)
    (qx : Q x = B) (edge : K.Adj x y) (endEdge : K.Adj y w)
    (mark : ∀ i, Q i ≠ P i →
      ((i = x ∨ i = w) ∧ Q i = B) ∨ (K.Adj x i ∧ P i = B ∧ Q i = A)) :
    Vertex.Step K P Q := by
  let d := A + B
  have nz : d ≠ 0 := fun h =>
    diff ((show ∀ x y : Ink, x + y = 0 → x = y by decide) _ _ h)
  have f : B = A + d := (show ∀ i j : Ink, j = i + (i+j) by decide) _ _
  have g : A = B + d := (show ∀ i j : Ink, i = j + (i+j) by decide) _ _
  refine flip_of (l := P) (x := x) ok nz (by rw [tx,qx]; exact f) ?_
  have head : (Vertex.chains K P d).Adj x y := ⟨edge,by rw [tx,ty]⟩
  have tail : (Vertex.chains K P d).Adj y w := ⟨endEdge,by rw [ty,tw,add_comm]⟩
  intro i ne
  rcases mark i ne with ⟨rfl|rfl,h⟩ | ⟨a,b,c⟩
  · exact ⟨by rw [tx,h]; exact f,.refl _⟩
  · exact ⟨by rw [tw,h]; exact f,head.reachable.trans tail.reachable⟩
  exact ⟨by rw [b,c]; exact g,SimpleGraph.Adj.reachable ⟨a,by rw [tx,b]⟩⟩

variable (a : Row G s t) (b : Row H u z)

private theorem axis_ne :
    ∀ i, q₀.stem i ≠ p₀.stem i → i = 5 ∧ q₀.stem i = 3 := by decide

private theorem slot_ne :
    ∀ j, InRow j → q₀.north j ≠ p₀.north j → p₀.north j = 3 ∧ q₀.north j = 2 := by
  unfold InRow
  decide

theorem describe (l n : Field Pocket Pocket)
    (ax : ∀ i, n.stem i ≠ l.stem i → i = 5 ∧ n.stem i = 3)
    (peg_ne : ∀ j, InRow j → n.north j ≠ l.north j → l.north j = 3 ∧ n.north j = 2)
    (fst : n.north 1 = 3) (right_eq : n.north 2 = l.north 2) (low : n.south = l.south)
    (i) (ne : (fill a b n).all i ≠ (fill a b l).all i) :
    ((i = up left ∨ i = axis 5) ∧ (fill a b n).all i = 3) ∨
    ((body G s t H u z).Adj (up left) i ∧ (fill a b l).all i = 3 ∧
      (fill a b n).all i = 2) := by
  cases i with
  | axis j =>
    have d := ax j ne
    exact .inl ⟨.inr (congrArg axis d.1),d.2⟩
  | up r =>
    cases r with
    | left => exact .inl ⟨.inl rfl,fst⟩
    | right => exact False.elim (ne right_eq)
    | peg i =>
      exact .inr ⟨bridge _,peg_ne _ (a.small i) ne⟩
  | down j =>
    exact False.elim (ne (congrFun low (index b.fold j)))

theorem switch (ok : Vertex.Proper (body G s t H u z) (fill a b q₀).ink) :
    Vertex.Step (body G s t H u z) (fill a b p₀).ink (fill a b q₀).ink := by
  refine linked (P := (fill a b p₀).ink) (x := up left) (y := up (peg s)) (w := axis 5)
    ok (number.symm.injective.ne (by decide : (2 : C) ≠ 3)) rfl ?_ rfl rfl
    (bridge _) connector ?_
  · change number.symm (p₀.north (a.fold s)) = _
    rw [a.front]
    rfl
  intro i ne
  rcases describe a b p₀ q₀ axis_ne slot_ne rfl rfl rfl i
      (fun h => ne (congrArg number.symm h)) with
    ⟨d,k⟩|⟨d,k,h⟩
  · exact .inl ⟨d,congrArg number.symm k⟩
  exact .inr ⟨d,congrArg number.symm k,congrArg number.symm h⟩

end
end FourColor.Augment.Local.Port.Door.Twins
