import MettapediaFourColor.HexTurnArray

/-!
# Two binary fields that differ at adjacent pentagons
-/
namespace FourColor.HexTurn
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

variable {V : Type} {G : SimpleGraph V} {l r p q : V → F2} {c : F2}

/-- A binary field with both bits on each triangle. -/
def WeakField (G : SimpleGraph V) (l : V → F2) :=
  ∀ ⦃x y z⦄, G.Adj x y → G.Adj y z → G.Adj z x → l x = l y → l y ≠ l z

/-- Only one of the two induced graphs has to be bipartite. -/
def HalfField (G : SimpleGraph V) (l : V → F2) (c : F2) :=
  WeakField G l ∧ ∃ p : V → F2, ∀ ⦃x y⦄, G.Adj x y → l x = c → l y = c → p x ≠ p y

theorem common_bit {x y z : F2} (xy : x ≠ y) (xz : x ≠ z) : y = z :=
  add_left_cancel (((f2_add_eq_one_iff_ne _ _).mpr xy).trans
    ((f2_add_eq_one_iff_ne _ _).mpr xz).symm)

theorem one_of_two {x y : F2} (xy : x ≠ y) (z : F2) : z = x ∨ z = y := by
  by_cases zx : z = x
  · exact .inl zx
  exact .inr (common_bit (Ne.symm zx) xy)

theorem Proper.weak_field {p : V → Paint} (h : Proper G p) : WeakField G (fun x => (p x).1) := by
  intro x y z xy yz zx a b
  have ab : (p y).2 ≠ (p x).2 := fun e => h x xy (Prod.ext a e.symm)
  have bc : (p y).2 ≠ (p z).2 := fun e => h y yz (Prod.ext b e)
  exact h z zx (Prod.ext (a.trans b).symm (common_bit bc ab))

theorem Proper.half_field {p : V → Paint} (h : Proper G p) (c : F2) :
    HalfField G (fun x => (p x).1) c :=
  ⟨h.weak_field, fun x => (p x).2,fun x _ e u v d => h x e (Prod.ext (u.trans v.symm) d)⟩

/-- Three successive exterior edges on one side of the common edge. -/
def ThreeSteps (x a k b i : F2) :=
  (x = a → a ≠ k) ∧ (x = k → k ≠ b) ∧ (x = b → b ≠ i)

theorem varied_edge {x y a b : F2} (d : x ≠ y)
    (s : x = a → a ≠ b) (t : y = a → a ≠ b) : a ≠ b :=
  (one_of_two d a).elim (fun e => s e.symm) (fun e => t e.symm)

theorem ThreeSteps.vary {x y a k b i : F2} (s : ThreeSteps x a k b i)
    (t : ThreeSteps y a k b i) (d : x ≠ y) : a = b ∧ k = i ∧ a ≠ i := by
  have e := varied_edge d s.1 t.1
  have f := varied_edge d s.2.1 t.2.1
  have g := varied_edge d s.2.2 t.2.2
  have p := common_bit e.symm f
  exact ⟨p,common_bit f.symm g,fun v => g (p.symm.trans v)⟩

/-- The two triangles incident with the centre edge. -/
def Shared (x y a i : F2) := x = y → x ≠ a ∧ x ≠ i

theorem Shared.ne {x y a i : F2} (s : Shared x y a i) (u : a ≠ i) : x ≠ y :=
  fun e => u (common_bit (s e).1 (s e).2)

theorem Shared.other {x y X Y a i : F2} (s : Shared x y a i) (t : Shared X Y a i)
    (u : a ≠ i) (d : x ≠ X ∨ y ≠ Y) : x ≠ X ∧ y ≠ Y := by
  have p := s.ne u
  have q := t.ne u
  exact ⟨fun e => d.elim (· e) (· (common_bit p (e.symm ▸ q))),
    fun e => d.elim (· (common_bit p.symm (e.symm ▸ q.symm))) (· e)⟩

structure EightFaces (x y a k b i c j : F2) : Prop where
  inside : Shared x y a i
  first : ThreeSteps x a k b i
  second : ThreeSteps y i c j a

/-- Changing just one end is impossible. A changed end forces
alternation along three edges, so that the two common neighbours
have opposite bits. This forces the other end to change as well. -/
theorem EightFaces.change {x y X Y a k b i c j : F2}
    (s : EightFaces x y a k b i c j) (t : EightFaces X Y a k b i c j)
    (d : x ≠ X ∨ y ≠ Y) :
    x ≠ y ∧ X ≠ Y ∧ x ≠ X ∧ y ≠ Y ∧ a = b ∧ a = c ∧ i = j ∧ i = k ∧ a ≠ i := by
  have ai : a ≠ i := d.elim (fun h => (s.first.vary t.first h).2.2)
    (fun h => (s.second.vary t.second h).2.2.symm)
  have both := s.inside.other t.inside ai d
  obtain ⟨ab,ki,_⟩ := s.first.vary t.first both.1
  obtain ⟨ij,ca,_⟩ := s.second.vary t.second both.2
  exact ⟨s.inside.ne ai,t.inside.ne ai,both.1,both.2,ab,ca.symm,ij,ki.symm,ai⟩

end
end FourColor.HexTurn
