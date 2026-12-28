import Mettapedia.Combinatorics.WitnessRigidity.SkipEdgeAccounting

/-!
# Orienting each edge according to the actual query order
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SkipEdge
open Finset CrossMass CrossRead SkipLaw SkipTrace
open scoped Classical

variable {I B : Type*}

noncomputable section

variable {G : I → I → Prop} {x y z : Bits I} {i j : I} {U F : Finset I}
variable {b : Block I} {d : B → Block I} {a c : B} {w m : Bits I → ℝ} {P : Bits I → Prop}
variable {H K : Finset (I × I)} {p q : I × I} {O : Bits I → Finset I}
variable [Fintype I]
variable [Fintype B] {h r e : ℕ}

def orderPair (d : B → Block I) (a : B) (x : Bits I) (p : I × I) :=
  if p.1 ∈ (d a).reads x then p else p.swap

omit [Fintype I] [Fintype B] in
theorem order_ok (hn : a ≠ c) (hp : Crossed d a c x p) :
    Private d a x (orderPair d a x p).1 ∧ Private d c x (orderPair d a x p).2 := by
  rcases hp with hp|hp
  · simpa [orderPair,hp.1.1] using hp
  · have hh : p.1 ∉ (d a).reads x := fun h => hn (hp.1.2 a h)
    simpa [orderPair,hh] using And.symm hp

omit [Fintype I] [Fintype B] in
theorem ordered (d : B → Block I) (a : B) (x : Bits I) (p : I × I) :
    orderPair d a x p = p ∨ orderPair d a x p = p.swap := by
  unfold orderPair;split <;> simp

omit [Fintype I] [Fintype B] in
theorem Induced.orient {J : Type*} (hi : Induced G H)
    {g : J → I × I} (hin : ∀ j, g j ∈ H) (hg : Function.Injective g)
    (d : B → Block I) (a : B) (x : Bits I) :
    Pairs (fun j => (orderPair d a x (g j)).1) (fun j => (orderPair d a x (g j)).2) := by
  have hh (j : J) : Incident (g j) (orderPair d a x (g j)).1 ∧
      Incident (g j) (orderPair d a x (g j)).2 := by
    rcases ordered d a x (g j) with he|he <;> simp [Incident,he]
  refine ⟨?_,?_,?_⟩
  · intro j k he
    dsimp only at he
    exact hg (hi.disjoint (hin j) (hin k) (hh j).1 (by rw [he];exact (hh k).1))
  · intro j k he
    dsimp only at he
    exact hg (hi.disjoint (hin j) (hin k) (hh j).2 (by rw [he];exact (hh k).2))
  · intro j k he
    dsimp only at he
    have hl := hg (hi.disjoint (hin j) (hin k) (hh j).1 (by rw [he];exact (hh k).2))
    subst k
    rcases ordered d a x (g j) with hu|hu
    · rw [hu] at he; exact hi.different _ (hin j) he
    · rw [hu] at he; exact hi.different _ (hin j) he.symm

omit [Fintype B] in
theorem induced_edge (hi : Induced G K) (hs : ∀ i j, G i j → G j i) (hp : p ∈ K)
    (d : B → Block I) (a : B) (x : Bits I) :
    residual G (excluded K) (orderPair d a x p).1 (orderPair d a x p).2 ∧
    Link (lhs K) (rhs K) (orderPair d a x p).1 (orderPair d a x p).2 := by
  rcases ordered d a x p with hu|hu
  · rw [hu]
    exact ⟨⟨hi.arc _ hp,endpoints hp⟩,⟨p,hp⟩,Or.inl ⟨rfl,rfl⟩⟩
  · rw [hu]
    exact ⟨⟨hs _ _ (hi.arc _ hp),(endpoints hp).symm⟩,⟨p,hp⟩,Or.inr ⟨rfl,rfl⟩⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.SkipEdge
