import Mettapedia.Combinatorics.WitnessRigidity.MenuSumLocal

/-!
# Forgetting local multiplicities on an arbitrary offer
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.MenuSum
open Finset Priced JointRank
open scoped Classical

variable {I X Y P U V : Type*} [Fintype I] [Preorder P]

theorem projection (R : U → V → Prop) (E : X → Prop) (D : Y → Prop)
    (u : X → U) (v : Y → V) (s : Finset X) :
    freeWidth (fun x y => (E x ∧ D y) ∧ R (u x) (v y)) s ≤ freeWidth R (s.image u) := by
  let G := fun x y => (E x ∧ D y) ∧ R (u x) (v y)
  obtain ⟨x,y,h⟩ := (free_iff (R := G) (t := s)).mp le_rfl
  have unique i j (ok : R (u (x i)) (v (y j))) : i = j :=
    h.2.2.2 i j trivial ⟨⟨(h.2.2.1 i).1.1,(h.2.2.1 j).1.2⟩,ok⟩
  apply free_iff.mpr
  refine ⟨u ∘ x,v ∘ y,?_,fun i => mem_image_of_mem u (h.2.1 i),
    fun i => (h.2.2.1 i).2,fun i j _ => unique i j⟩
  intro i j e
  apply unique
  change u (x i) = u (x j) at e
  exact e.symm ▸ (h.2.2.1 j).2

variable {A B : I → Type*} (R : ∀ i, A i → B i → Prop)
    (E : I → X → Prop) (D : I → Y → Prop)
    (u : ∀ i, X → A i) (v : ∀ i, Y → B i)

theorem sum (s : Finset X) :
    freeWidth (accepts (usingState E D R u v)) s ≤
      ∑ i, freeWidth (R i) (s.image (u i)) := by
  apply (subadditive (usingState E D R u v) (fun _ _ => (0:ℕ)) s).trans
  exact sum_le_sum fun i _ => projection (R i) (E i) (D i) (u i) (v i) s

/-- A common budget can be met through any state. Different states may have
incomparable costs, so the set of attainable budgets need not be principal. -/
def within (p : ∀ i, A i → B i → P) (x : X) (z : Y × P) :=
  ∃ i, (E i x ∧ D i z.1) ∧ R i (u i x) (v i z.1) ∧ p i (u i x) (v i z.1) ≤ z.2

theorem cost (p : ∀ i, A i → B i → P) (s : Finset X) :
    freeWidth (within R E D u v p) s ≤ ∑ i, width (R i) (p i) (s.image (u i)) := by
  have h := sum (fun i => test (R i) (p i)) E (fun i (z : Y × P) => D i z.1) u
    (fun i z => (v i z.1,z.2)) s
  simp only [threshold] at h
  exact h

end Mettapedia.Combinatorics.WitnessRigidity.MenuSum
