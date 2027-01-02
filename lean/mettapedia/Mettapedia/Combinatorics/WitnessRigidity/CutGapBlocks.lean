import Mettapedia.Combinatorics.WitnessRigidity.CutGapContraction

/-!
# A three-block lower bound for shared states

The middle block may use every ordered pair of states. We impose
no restriction on the algebraic complexity within any block.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CutGap
open Finset Matrix PrefixRank
open scoped Classical

variable {K R A U V W : Type*} [Field K] [CommRing R] [Algebra K R]
variable [AddCommGroup A] [Module K A] {w : ℕ}

variable [Fintype U] [Fintype V] [Fintype W]

theorem obstruction {π : R →ₗ[K] K} {τ : R →ₗ[K] A} (test : Cubic π τ)
    {f : U → V → W → R}
    (ind : LinearIndependent K (fun t : U × V × W => τ (f t.1 t.2.1 t.2.2)))
    {I J : Type*} [Fintype I] [Fintype J]
    (l : U → I → R) (m : V → I × J → R) (r : W → J → R)
    (eq : ∀ x y z, f x y z = ∑ p : I × J, l x p.1 * m y p * r z p.2) :
    Fintype.card U ≤ Fintype.card I ∨
    Fintype.card V ≤ Fintype.card I * Fintype.card J ∨
    Fintype.card W ≤ Fintype.card J := by
  by_contra! h
  obtain ⟨a,ha,la⟩ := annihilate π l h.1
  obtain ⟨b,hb,mb⟩ := annihilate π m (by rw [Fintype.card_prod]; exact h.2.1)
  obtain ⟨c,hc,rc⟩ := annihilate π r h.2.2
  apply detects τ f ind ha hb hc
  let g (p : I × J) x y z := l x p.1 * m y p * r z p.2
  have E : f = fun x y z => ∑ p, g p x y z := by funext x y z; exact eq x y z
  rw [E, contract_sum a b c g, map_sum]
  refine sum_eq_zero fun p _ => ?_
  unfold g
  rw [contract_product]
  exact test _ _ _ (la _) (mb _) (rc _)

theorem triple {π : R →ₗ[K] K} {τ : R →ₗ[K] A} (test : Cubic π τ)
    {f : U → V → W → R}
    (ind : LinearIndependent K (fun t : U × V × W => τ (f t.1 t.2.1 t.2.2)))
    (P : U → Matrix (Fin w) (Fin w) R) (Q : V → Matrix (Fin w) (Fin w) R)
    (T : W → Matrix (Fin w) (Fin w) R) (i j : Fin w)
    (eq : ∀ x y z, f x y z = (P x * (Q y * T z)) i j) :
    Fintype.card U ≤ w ∨ Fintype.card V ≤ w*w ∨ Fintype.card W ≤ w := by
  have h := obstruction test (f := f) ind (fun x l => P x i l)
    (fun y p => Q y p.1 p.2) (fun z k => T z k j)
  simp only [Fintype.card_fin] at h
  apply h
  intro x y z
  simp only [eq,Matrix.mul_apply,Fintype.sum_prod_type,Finset.mul_sum,mul_assoc]

end Mettapedia.Combinatorics.WitnessRigidity.CutGap
