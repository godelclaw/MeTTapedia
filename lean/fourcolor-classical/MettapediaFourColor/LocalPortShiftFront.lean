import MettapediaFourColor.LocalPortMomentMass

/-!
# Solving the two remaining shifts by actual components
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Shift
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

variable {W : Type} {G : SimpleGraph W} {p q : W → Ink} {x y i j : W}
  {a b c : Ink} {S T : W → Prop}

/-- Two distinct nonzero shifts specify the third one by addition. -/
structure Basis (a b : Ink) : Prop where
  left : a ≠ 0
  right : b ≠ 0
  diff : a ≠ b

theorem Basis.third (f : Basis a b) : a + b ≠ 0 :=
  fun eq => f.diff ((ink_zero _ _).mp eq)

theorem shift_twice (x a : Ink) : x + a + a = x := by
  rw [add_assoc,(ink_zero _ _).mpr rfl,add_zero]

theorem collide (x y a b : Ink) : x + a = y + b ↔ x + y = a + b := by
  exact (show ∀ x y a b : Ink, x + a = y + b ↔ x + y = a + b by decide +kernel) x y a b

/-- An outside vertex across an edge with the specified difference. -/
def Front (G : SimpleGraph W) (p : W → Ink) (S : W → Prop) (c : Ink) (i : W) :=
  ¬S i ∧ ∃ j, S j ∧ G.Adj j i ∧ p j + p i = c

abbrev Track (G : SimpleGraph W) (p : W → Ink) (S : W → Prop) (a : Ink) :=
  Vertex.chains (erase G S) p a

def Forced (G : SimpleGraph W) (p : W → Ink) (S : W → Prop) (a b : Ink) (i : W) :=
  ∃ j, Front G p S (a + b) j ∧ (Track G p S a).Reachable j i

def Clear (G : SimpleGraph W) (p : W → Ink) (S : W → Prop) (a b : Ink) (y : W) :=
  ¬Forced G p S a b y ∧ ∀ i, Forced G p S a b i → ¬Front G p S b i

theorem Front.forced (h : Front G p S (a + b) i) : Forced G p S a b i :=
  ⟨i,h,.rfl⟩

theorem Forced.out (h : Forced G p S a b i) : ¬S i := by
  obtain ⟨k,u,t⟩ := h
  rw [reachable_iff_reflTransGen] at t
  induction t with
  | refl => exact u.1
  | tail _ e _ => exact e.1.2.1

theorem Forced.next (h : Forced G p S a b i) (e : (Track G p S a).Adj i j) :
    Forced G p S a b j := by
  obtain ⟨k,u,t⟩ := h
  exact ⟨k,u,t.trans e.reachable⟩

def paint (G : SimpleGraph W) (p : W → Ink) (S : W → Prop) (a b : Ink) (i : W) :=
  p i + if S i then a else if Forced G p S a b i then a + b else b

theorem inside (h : S i) : paint G p S a b i = p i + a := by
  rw [paint,ite_eq_left h]

theorem Forced.ink (h : Forced G p S a b i) : paint G p S a b i = p i + (a + b) := by
  rw [paint,ite_eq_right h.out,ite_eq_left h]

theorem outside (h : ¬S i) (r : ¬Forced G p S a b i) :
    paint G p S a b i = p i + b := by rw [paint,ite_eq_right h,ite_eq_right r]

theorem between (clear : Clear G p S a b y) (e : G.Adj i j) (si : S i) (sj : ¬S j) :
    paint G p S a b i ≠ paint G p S a b j := by
  rw [inside si]
  by_cases h : Forced G p S a b j
  · rw [h.ink,Ne,collide,← add_assoc,(ink_zero _ _).mpr rfl,zero_add]
    exact fun eq => clear.2 j h ⟨sj,i,si,e,eq⟩
  rw [outside sj h,Ne,collide]
  exact fun eq => h (Front.forced ⟨sj,i,si,e,eq⟩)

theorem separate (e : G.Adj i j) (h : Forced G p S a b i) (v : ¬S j)
    (n : ¬Forced G p S a b j) : paint G p S a b i ≠ paint G p S a b j := by
  rw [h.ink,outside v n,Ne,collide,shift_twice]
  exact fun eq => n (h.next ⟨⟨h.out,v,e⟩,eq⟩)

/-- The only possible original conflict crosses the cut. Inside and
outside each have proper original colours. -/
theorem restore (d : Defect G x y p) (sx : S x) (sy : ¬S y)
    (clear : Clear G p S a b y) : Vertex.Proper G (paint G p S a b) := by
  intro i j e
  have no (same : S i ↔ S j) : p i ≠ p j := by
    intro eq
    rcases d.2 e eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact sy (same.mp sx)
    · exact sy (same.mpr sx)
  by_cases u : S i
  · by_cases v : S j
    · rw [inside u,inside v,Ne,add_right_cancel_iff]
      exact no (iff_of_true u v)
    exact between clear e u v
  by_cases v : S j
  · exact (between clear e.symm v u).symm
  have bad := no (iff_of_false u v)
  by_cases h : Forced G p S a b i
  · by_cases k : Forced G p S a b j
    · rw [h.ink,k.ink,Ne,add_right_cancel_iff]
      exact bad
    exact separate e h v k
  by_cases k : Forced G p S a b j
  · exact (separate e.symm k u h).symm
  rw [outside u h,outside v k,Ne,add_right_cancel_iff]
  exact bad

end
end FourColor.Augment.Local.Port.Dual.Moment.Shift
