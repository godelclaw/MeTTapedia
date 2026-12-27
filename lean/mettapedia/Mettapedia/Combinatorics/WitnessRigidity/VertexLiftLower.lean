import Mettapedia.Combinatorics.WitnessRigidity.VertexLiftChart

/-!
# Seven bits are necessary when only a violated vertex is requested
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.VertexLift
open Finset SignedSearch ClauseLift
open scoped Classical

noncomputable section

theorem certificate (h : U) : Certificate (wins h) (points h) (fun _ => 384) := by
  intro v A B ok
  have pos : ∀ s : U, 0 ≤ fee s := by decide +kernel
  refine le_trans (projection (points h) A B (selector v) (starInput h v)
    good (fun j => fee j.1) (fun j => pos j.1)
    (fun x hx y hy => admissible (ok x hx y hy)) ?_) (star_bound _)
  intro i j g
  refine section_bound _ _ _ (kernel j.1) (fun x => (view v x).2)
    (other v i j) ?_ ?_ ?_ (prices _)
  · intro x hx z hz e
    exact injective v (Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hz).2.symm) e)
  · exact fun _ hy _ hz e => distinguish (mem_filter.mp hy).2 (mem_filter.mp hz).2 e
  · exact fun _ hx _ hy => chart (mem_filter.mp hx).2 (mem_filter.mp hy).2 g

theorem rectangles {J : Type*} [Fintype J] (h : U) (l : J → V)
    (A : J → Finset E) (B : J → Finset Column)
    (legal : ∀ j, Valid (wins h) (l j) (A j) (B j))
    (cover : ∀ x y, ∃! j, x ∈ A j ∧ y ∈ B j) : 70 ≤ Fintype.card J := by
  have e := partition (certificate h) l A B legal cover
  simp only [full,sum_const,card_univ,nsmul_eq_mul] at e
  omega

abbrev Search := Tree E Column V

def solves (h : U) (p : Search) := ∀ x y, wins h (p.output x y) x y

theorem lower (h : U) (p : Search) (ok : solves h p) : 70 ≤ p.leaves ∧ 7 ≤ p.depth := by
  have e := p.lower (certificate h) univ univ (fun x _ y _ => ok x y)
  rw [full,Tree.uniform] at e
  have n : 70 ≤ p.leaves := by omega
  refine ⟨n,?_⟩
  by_contra! h
  have := n.trans (p.size.trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show p.depth ≤ 6 by omega)))
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.VertexLift
