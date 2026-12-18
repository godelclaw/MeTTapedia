import MettapediaFourColor.LocalOpening

/-!
# The local form of a one-zero flow

The reference two-vertex reduction and a smaller-map colouring give
a conserved flow vanishing on just one edge. The two other colours
at each end coincide. Thus one of the three nonzero colours is
absent from both ends.
-/
namespace FourColor.Augment.Local
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

abbrev Ink := Mettapedia.GraphTheory.FourColor.Color

variable {V : Type} {G : SimpleGraph V} {x y : V}

structure Single (G : SimpleGraph V) (x y : V) (f : Sym2 V → Ink) : Prop where
  edge : G.Adj x y
  zero : ∀ i j, G.Adj i j → (f s(i,j) = 0 ↔ s(i,j) = s(x,y))
  sum : ∀ i a b c, G.Adj i a → G.Adj i b → G.Adj i c →
    a ≠ b → a ≠ c → b ≠ c → f s(i,a) + (f s(i,b) + f s(i,c)) = 0

variable {f : Sym2 V → Ink}

theorem Single.swap (s : Single G x y f) : Single G y x f :=
  ⟨s.edge.symm,fun i j h => (s.zero i j h).trans (by rw [Sym2.eq_swap (a := y)]),s.sum⟩

variable [Fintype V] [DecidableRel G.Adj]

theorem Single.ends (g : Geometry G) (s : Single G x y f) :
    ∃ a : Ink, ∀ j, G.Adj x j → f s(x,j) = 0 ∨ f s(x,j) = a := by
  obtain ⟨b,c,hb,hc,yb,yc,bc⟩ := arms g s.edge
  have z := (s.zero x y s.edge).mpr rfl
  have k := s.sum x y b c s.edge hb hc yb yc bc
  rw [z,zero_add] at k
  have eq : f s(x,b) = f s(x,c) :=
    (show ∀ u v : Ink, u + v = 0 → u = v by decide +kernel) _ _ k
  obtain ⟨d,dy,db,o⟩ := last_neighbor g s.edge hb yb
  have cd := ((o c).mp hc).resolve_left yc.symm
  have w := cd.resolve_right bc.symm
  subst d
  refine ⟨f s(x,b),fun j h => ?_⟩
  rcases (o j).mp h with rfl|rfl|rfl
  · exact .inl z
  · exact .inr eq.symm
  exact .inr rfl

theorem Single.missing (g : Geometry G) (s : Single G x y f) :
    ∃ a : Ink, a ≠ 0 ∧ ∀ i, i = x ∨ i = y → ∀ j, G.Adj i j → f s(i,j) ≠ a := by
  obtain ⟨u,h⟩ := s.ends g
  obtain ⟨v,k⟩ := s.swap.ends g
  obtain ⟨a,z,l,r⟩ :=
    (show ∀ u v : Ink, ∃ a : Ink, a ≠ 0 ∧ u ≠ a ∧ v ≠ a by decide +kernel) u v
  refine ⟨a,z,?_⟩
  rintro i (rfl|rfl) j e t
  · exact (h j e).elim (fun b => z (t.symm.trans b)) (fun b => l (b.symm.trans t))
  exact (k j e).elim (fun b => z (t.symm.trans b)) (fun b => r (b.symm.trans t))

end
end FourColor.Augment.Local
