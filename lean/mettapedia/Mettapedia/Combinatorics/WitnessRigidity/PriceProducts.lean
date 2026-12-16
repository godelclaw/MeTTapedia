import Mettapedia.Combinatorics.WitnessRigidity.CostSimulation

/-!
# Multiplying families with bounded restriction costs

For a product under AND, the cost of the absorbing zero can
be paid by a single factor. This is cheaper than asking every
factor to supply both constants at its own budget.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace DeMorgan

variable {c n P Q d m U V : ℕ} {D E : Diagram}

namespace Diagram

def Partial (D : Diagram) (P Q : ℕ) := ∀ r, r ≠ .inl false → D.Within P Q r

theorem Within.pair {x : Code D.Live} {y : Code E.Live} (h : D.Within P Q x)
    (g : E.Within U V y) : (node false D E).Within (P+U) (Q+V) (step false x y) := by
  obtain ⟨⟨a,i,j⟩,⟨b,k,l⟩⟩ := h
  obtain ⟨⟨c,m,n⟩,⟨d,r,s⟩⟩ := g
  exact ⟨⟨(a,c),congrArg₂ (step false) i m,Nat.add_le_add j n⟩,
    ⟨(b,d),congrArg₂ (step false) k r,Nat.add_le_add l s⟩⟩

theorem Partial.pair (h : D.Partial P Q) (g : E.Partial U V) :
    (node false D E).Partial (P+U) (Q+V) := by
  rintro (b|i|j|⟨i,j⟩) ne
  · cases b
    · exact (ne rfl).elim
    exact (h (.inl true) (by simp)).pair (g (.inl true) (by simp))
  · exact (h (.inr i) (by simp)).pair (g (.inl true) (by simp))
  · exact (h (.inl true) (by simp)).pair (g (.inr j) (by simp))
  exact (h (.inr i) (by simp)).pair (g (.inr j) (by simp))

theorem Partial.finish (h : D.Partial P Q) (k : D.Within P Q (.inl false)) : D.Supplies P Q := by
  intro r
  by_cases e : r = .inl false
  · exact e.symm ▸ k
  exact h _ e

theorem Within.kill (h : D.Within P Q (.inl false)) (u : Formula E) :
    (node false D E).Within P Q (.inl false) := by
  obtain ⟨⟨a,i,j⟩,⟨b,k,l⟩⟩ := h
  obtain ⟨x,hx⟩ := u.extreme true
  obtain ⟨y,hy⟩ := u.extreme false
  refine ⟨⟨(a,x),?_,?_⟩,⟨(b,y),?_,?_⟩⟩
  · exact (absorb_iff (a := false) (x := D.cut a) (y := E.cut x)).mpr (.inl i)
  · simpa only [node,hx,Nat.add_zero] using j
  · exact (absorb_iff (a := false) (x := D.cut b) (y := E.cut y)).mpr (.inl k)
  · simpa only [node,hy,Nat.add_zero] using l

end Diagram

def Admits (c n P Q : ℕ) : Prop :=
  ∃ D, Formula D ∧ D.c = c ∧ D.n = n ∧ D.Supplies P Q

theorem Admits.weaken (h : Admits c n P Q) (x : P ≤ U) (y : Q ≤ V) :
    Admits c n U V := by
  obtain ⟨D,t,i,j,h⟩ := h
  exact ⟨D,t,i,j,h.weaken x y⟩

theorem Admits.swap (h : Admits c n P Q) : Admits c n Q P := by
  obtain ⟨D,t,i,j,h⟩ := h
  obtain ⟨E,u,k,l,g⟩ := Diagram.flip t
  exact ⟨E,u,k.trans i,l.trans j,g.transfer h⟩

theorem Admits.extend (h : Admits c n P Q) (u : Formula E)
    (i : E.c = d) (j : E.n = m) (g : E.Partial U V) :
    Admits (c+d) (n+m) (P+U) (Q+V) := by
  obtain ⟨D,t,f,e,h⟩ := h
  have p : D.Partial P Q := fun r _ => h r
  exact ⟨_,.node false t u,congrArg₂ Nat.add f i,congrArg₂ Nat.add e j,
    (p.pair g).finish (((h _).weaken (Nat.le_add_right P U) (Nat.le_add_right Q V)).kill u)⟩

theorem Admits.grow (g : D.Grows) (i : D.c = c) (j : D.n ≤ n) (h : D.Supplies P Q) :
    Admits c n P Q := by
  obtain ⟨E,u,f,e,k⟩ := g (n-D.n)
  exact ⟨E,u,f.trans i,by omega,k.transfer h⟩

end DeMorgan

end Mettapedia.Combinatorics.WitnessRigidity
