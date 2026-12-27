import MettapediaFourColor.LocalPortPipeBarrier

/-!
# A test for a single connected exchange

Each edge has one index, even at the joins. A change to a fixed pair
of colours is certified by an edge whose change already forces the
rest of the exchange in every legal subchange.
-/
namespace FourColor.Augment.Local.Port.Pipe
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

abbrev Index (n : ℕ) :=
  Fin 5 ⊕ Mouth ⊕ Fin 11 ⊕ ((Fin (n + 1)) × Column) ⊕
    (Fin n × Column) ⊕ (Fin n × Column) ⊕ Column

variable {n : ℕ} {f g h : Field n} {a : Ink} {X : Type}

def Rows.get (f : Rows n X) : Index n → X :=
  Sum.elim f.pent <| Sum.elim f.link <| Sum.elim f.turn <|
  Sum.elim (Function.uncurry f.wire) <| Sum.elim (Function.uncurry f.right) <|
  Sum.elim (Function.uncurry f.left) f.top

theorem Rows.ext_get {f g : Rows n X} (e : ∀ i, f.get i = g.get i) : f = g := by
  have p := funext (fun i => show f.pent i = g.pent i from e (.inl i))
  have b := funext (fun i => show f.link i = g.link i from e (.inr (.inl i)))
  have t := funext (fun i => show f.turn i = g.turn i from e (.inr (.inr (.inl i))))
  have w := funext (fun j => funext (fun i => show f.wire j i = g.wire j i from
    e (.inr (.inr (.inr (.inl (j,i)))))))
  have r := funext (fun j => funext (fun i => show f.right j i = g.right j i from
    e (.inr (.inr (.inr (.inr (.inl (j,i))))))))
  have l := funext (fun j => funext (fun i => show f.left j i = g.left j i from
    e (.inr (.inr (.inr (.inr (.inr (.inl (j,i)))))))))
  have u := funext (fun i => show f.top i = g.top i from
    e (.inr (.inr (.inr (.inr (.inr (.inr i)))))))
  cases f
  cases g
  simp_all only

theorem cost_eq (f g : Field n) : cost f g = dist f.get g.get := by
  simp only [cost,dist,Rows.get,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
    Fintype.sum_prod_type,Function.uncurry_apply_pair,Finset.sum_add_distrib, add_assoc]

theorem cost_zero : cost f g = 0 ↔ f = g := by
  constructor
  · intro h
    apply Rows.ext_get
    intro i
    by_contra v
    have t := point i v
    rw [← cost_eq,h] at t
    omega
  rintro rfl
  simp [cost_eq,dist,bit]

def Part (f g h : Field n) := ∀ i, h.get i = f.get i ∨ h.get i = g.get i

theorem Part.add (t : Part f g h) : cost f h + cost h g = cost f g := by
  simp only [cost_eq,dist,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rcases t i with e|e <;> simp [e,bit]

theorem Part.reverse (t : Part f g h) : Part g f h := fun i => (t i).symm

theorem Part.all (t : Part f g h) (e : cost f g ≤ cost f h) : h = g :=
  cost_zero.mp (by have := t.add; omega)

def Pair (a : Ink) (f g : Field n) :=
  ∀ i, g.get i = f.get i ∨ g.get i = exchangeInk a (f.get i)

structure Atom (a : Ink) (f g : Field n) : Prop where
  fixed : a ≠ 0
  before : Legal f
  after : Legal g
  pair : Pair a f g
  whole : ∃ i, f.get i ≠ g.get i ∧
    ∀ h, Legal h → Part f g h → f.get i ≠ h.get i → h = g

end
end FourColor.Augment.Local.Port.Pipe
