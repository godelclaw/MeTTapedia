import Mettapedia.Combinatorics.WitnessRigidity.ClauseLiftChart
import Mettapedia.Combinatorics.WitnessRigidity.ClauseLiftRows

/-!
# Every disjoint partition needs at least 512 rectangles
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ClauseLift
open Finset SignedSearch
open scoped Classical

noncomputable section

theorem certificate (h : U) : Certificate (Legal h) (score h) (fun _ => 12) := by
  intro l A B ok
  rcases A.eq_empty_or_nonempty with a|⟨x,hx⟩
  · simp [mass,a]
  rcases B.eq_empty_or_nonempty with b|⟨y,hy⟩
  · simp [mass,b]
  refine section_bound _ A B residual (row l) (column h l) ?_ ?_ ?_ local_bound
  · intro u hu v hv e
    exact injective l.1 (Prod.ext ((ok u hu y hy).1.trans (ok v hv y hy).1.symm) e)
  · intro u hu v hv e
    exact columns (ok x hx u hu) (ok x hx v hv) e
  · exact fun u hu v hv => chart (ok u hu v hv)

theorem rectangles {J : Type*} [Fintype J] (h : U) (l : J → Label)
    (A : J → Finset E) (B : J → Finset Column)
    (legal : ∀ j, Valid (Legal h) (l j) (A j) (B j))
    (cover : ∀ x y, ∃! j, x ∈ A j ∧ y ∈ B j) : 512 ≤ Fintype.card J := by
  have e := partition (certificate h) l A B legal cover
  simp only [full,sum_const,card_univ,nsmul_eq_mul] at e
  omega

abbrev Protocol := Tree E Column Label

def Correct (h : U) (p : Protocol) := ∀ x y, Legal h (p.output x y) x y

theorem lower (h : U) (p : Protocol) (ok : Correct h p) : 512 ≤ p.leaves ∧ 9 ≤ p.depth := by
  have e := p.lower (certificate h) univ univ (fun x _ y _ => ok x y)
  rw [full,Tree.uniform] at e
  have n : 512 ≤ p.leaves := by omega
  refine ⟨n,?_⟩
  by_contra! h
  have := n.trans (p.size.trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show p.depth ≤ 8 by omega)))
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.ClauseLift
