import Mettapedia.Combinatorics.WitnessRigidity.TallyReflection
import Mettapedia.Combinatorics.WitnessRigidity.TopPowers

/-!
# What is left after charging for a difference

A family of independent squares in directions killed by the
derivative contributes a second factor. Interactions between
the fixed displacement and every free direction are arbitrary.
They enter only as linear terms inside the class.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Tally
open Finset Module Cross Cross.Ternary
variable {I Y T : Type*} [AddCommGroup Y] [Module F Y] [Fintype I] [Fintype T]
  {d : Y} {L : Word I →ₗ[F] Y} {B : Word I →ₗ[F] Word I →ₗ[F] Y} {c : Word I}

variable {R : Type*} [Fintype R]

def shift (w : R → Word I) (x : R → F) := ∑ i, x i • w i

omit [Fintype I] in
theorem pure (B : Word I →ₗ[F] Word I →ₗ[F] Y) (w : R → Word I)
    (e : ∀ i j, i ≠ j → crossTerm B (w i) (w j) = 0) (x : R → F) :
    B (shift w x) (shift w x) = ∑ i, x i ^ 2 • B (w i) (w i) := by
  classical
  have t : crossTerm B (shift w x) (shift w x) = ∑ i, x i ^ 2 • crossTerm B (w i) (w i) := by
    calc
      _ = ∑ i, ∑ j, x i • x j • crossTerm B (w i) (w j) := by
        simp only [crossTerm,shift,map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,
          smul_add,smul_sum,sum_add_distrib]
        conv_rhs =>
          lhs
          rw [sum_comm]
        congr 1
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => smul_comm _ _ _
      _ = _ := by
        apply sum_congr rfl
        intro i _
        rw [sum_eq_single i]
        · rw [pow_two,mul_smul]
        · intro j _ n
          rw [e _ _ n.symm,smul_zero,smul_zero]
        · simp
  simpa only [crossTerm,twice,smul_neg,sum_neg_distrib,neg_inj] using t

omit [Fintype I] in
theorem residual (d : Y) (L : Word I →ₗ[F] Y) (B : Word I →ₗ[F] Word I →ₗ[F] Y)
    (p : Word I) (w : R → Word I) (e : ∀ i j, i ≠ j → crossTerm B (w i) (w j) = 0)
    (ind : LinearIndependent F (fun i => B (w i) (w i))) :
    2 ^ Fintype.card R ≤ (Set.range fun x => eval d L B (p + shift w x)).ncard := by
  apply Top.squares _ (eval d L B p) (fun i => jacobian L B p (w i)) _ ind
  intro x
  rw [Ternary.expand,pure B w e]
  simp only [shift,map_sum,map_smul]

theorem charge (d : Y) {J : T → Type*} [∀ t, Fintype (J t)]
    (v : T → Word I) (w : ∀ t, J t → Word I)
    (ok : ∀ t x, legal (c+(v t + shift (w t) x)) ∧ legal (c-(v t + shift (w t) x)))
    (distinct : Function.Injective (fun t => jacobian L B c (v t)))
    (hidden : ∀ t i, jacobian L B c (w t i) = 0)
    (orth : ∀ t i j, i ≠ j → crossTerm B (w t i) (w t j) = 0)
    (ind : ∀ t, LinearIndependent F (fun i => B (w t i) (w t i))) :
    let N := (colours d L B).ncard
    let W := ∑ t, 2 ^ Fintype.card (J t)
    W ≤ N ^ 2 ∧ ∀ o : T, v o = 0 → W + N ≤ N ^ 2 + 2 ^ Fintype.card (J o) := by
  intro N W
  have a (t) (x : J t → F) :
      jacobian L B c (v t + shift (w t) x) = jacobian L B c (v t) := by
    simp [shift,map_sum,hidden]
  let U := layer d L B c (fun t x => v t + shift (w t) x)
  have lower (t : T) : 2 ^ Fintype.card (J t) ≤ (U t).ncard := by
    simpa only [U,layer,add_assoc] using residual d L B (c+v t) (w t) (orth t) (ind t)
  refine ⟨le_trans (sum_le_sum (fun t _ => lower t)) (layers d ok a distinct),?_⟩
  classical
  intro o z
  have cap := diagonal (finite d L B) distinct (inside d ok a) (o := o) (by simp [z])
  change (∑ t, (U t).ncard) + N ≤ N ^ 2 + (U o).ncard at cap
  rw [← sum_erase_add _ _ (mem_univ o)] at cap
  unfold W
  rw [← sum_erase_add _ _ (mem_univ o)]
  have l := sum_le_sum (s := univ.erase o) (fun t _ => lower t)
  omega

end Mettapedia.Combinatorics.WitnessRigidity.Tally
