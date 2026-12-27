import Mettapedia.Combinatorics.WitnessRigidity.ProofPullbackPair

/-!
# Crossed private witnesses cost at least one additional line
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ProofPullback
open Finset Mettapedia.Combinatorics.WitnessRigidity.Comparison
open scoped Classical

variable {X Y I : Type*}

noncomputable section

variable {m n : ℕ} {F : Source X Y m} {D : ℕ → Test X Y}

def crossing (F : Source X Y m) :=
  ∀ i j, i ≠ j → ∃ x z y w, exclusive F i x y ∧ exclusive F j z w ∧
    F i x w ∧ F j x w ∧ F i z y ∧ F j z y

theorem crossing.essential (h : crossing F) (wide : 2 ≤ m) : essential F := by
  intro i
  have two : 1 < #(univ : Finset (Fin m)) := by rw [card_univ,Fintype.card_fin]; omega
  obtain ⟨u,_,v,_,n⟩ := one_lt_card.mp two
  obtain ⟨j,e⟩ : ∃ j, i ≠ j := by
    by_cases t : i = u
    · exact ⟨v,t.symm ▸ n⟩
    exact ⟨u,t⟩
  obtain ⟨x,_,y,_,g,_⟩ := h i j e
  exact ⟨x,y,g⟩

theorem crossing.lower (h : crossing F) (wide : 2 ≤ m) : lower F (2*m) := by
  intro n D proof
  have e := h.essential wide
  have base := baseline e proof
  by_contra! less
  obtain ⟨i,j,ne,s,step,bad⟩ := first_merge e proof (by omega) wide
  obtain ⟨x,z,y,w,a,b,u,v,t,r⟩ := h _ _ ne
  exact (s.nested x z w y (step x w u v) (step z y t r)).elim
    (bad x y (Or.inl a)) (bad z w (Or.inr b))

/-- A rectangular partition specified by its sides. -/
def tiled (F : Source X Y m) (A : Fin m → X → Prop) (B : Fin m → Y → Prop) :=
  (∀ i x y, ¬F i x y ↔ A i x ∧ B i y) ∧
    ∀ x y, ∃! i, ¬F i x y

def incomparable {Z : Type*} (A : Fin m → Z → Prop) :=
  ∀ i j, i ≠ j → ∃ x, A i x ∧ ¬A j x

theorem tiled.crossing {A : Fin m → X → Prop} {B : Fin m → Y → Prop}
    (h : tiled F A B) (a : incomparable A) (b : incomparable B) : crossing F := by
  have single_cell (i x y) (l : A i x) (r : B i y) : exclusive F i x y := by
    have e := (h.1 i x y).mpr ⟨l,r⟩
    obtain ⟨_,_,u⟩ := h.2 x y
    exact ⟨e,fun j v => (u j v).trans (u i e).symm⟩
  intro i j n
  obtain ⟨x,xi,xj⟩ := a i j n
  obtain ⟨z,zj,zi⟩ := a j i n.symm
  obtain ⟨y,yi,yj⟩ := b i j n
  obtain ⟨w,wj,wi⟩ := b j i n.symm
  refine ⟨x,z,y,w,single_cell _ _ _ xi yi,single_cell _ _ _ zj wj,?_,?_,?_,?_⟩
  · exact by_contra fun e => wi ((h.1 _ _ _).mp e).2
  · exact by_contra fun e => xj ((h.1 _ _ _).mp e).1
  · exact by_contra fun e => zi ((h.1 _ _ _).mp e).1
  · exact by_contra fun e => yj ((h.1 _ _ _).mp e).2

end

end Mettapedia.Combinatorics.WitnessRigidity.ProofPullback
