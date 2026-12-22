import Mettapedia.Combinatorics.WitnessRigidity.CrossVanish
import Mathlib.Data.Set.Card

/-!
# An injective cube from independent derivative columns

We need orthogonality only for the chosen directions and only for
the symmetric part of the bilinear form. There is no condition on
its diagonal values.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Cross.Ternary
open Finset Module
variable {I Y : Type*} [AddCommGroup Y] [Module F Y] [DecidableEq I]

def sign (b : Bool) : F := if b then 1 else -1

variable [Fintype I]

def corner (w : I → Word I) (s : I → Bool) := ∑ i, sign (s i) • w i

omit [DecidableEq I] in
theorem diagonal (B : Word I →ₗ[F] Word I →ₗ[F] Y) (w : I → Word I)
    (e : ∀ i j, i ≠ j → crossTerm B (w i) (w j) = 0) (s : I → Bool) :
    B (corner w s) (corner w s) = ∑ i, B (w i) (w i) := by
  classical
  have t : crossTerm B (corner w s) (corner w s) = ∑ i, crossTerm B (w i) (w i) := by
    calc
      _ = ∑ i, ∑ j, sign (s i) • sign (s j) • crossTerm B (w i) (w j) := by
        simp only [crossTerm,corner,map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,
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
        · cases h : s i <;> simp [sign]
        · intro j _ n
          rw [e _ _ n.symm,smul_zero,smul_zero]
        · simp
  simpa only [crossTerm,twice,sum_neg_distrib,neg_inj] using t

omit [DecidableEq I] in
theorem cube (d : Y) (L : Word I →ₗ[F] Y) (B : Word I →ₗ[F] Word I →ₗ[F] Y)
    (c : Word I) (w : I → Word I)
    (ind : LinearIndependent F (fun i => (jacobian L B c).rangeRestrict (w i)))
    (e : ∀ i j, i ≠ j → crossTerm B (w i) (w j) = 0)
    (g : ∀ s, legal (c + corner w s)) :
    2 ^ Fintype.card I ≤ (eval d L B '' {x | legal x}).ncard := by
  classical
  let f (s : I → Bool) := eval d L B (c + corner w s)
  have inject : Function.Injective f := by
    intro s t h
    change eval .. = eval .. at h
    rw [expand,expand d L B c (corner w t),diagonal B w e,diagonal B w e,
        add_left_inj,add_right_inj] at h
    have eq : sign ∘ s = sign ∘ t := by
      apply ind.fintypeLinearCombination_injective
      apply Subtype.ext
      simpa only [Fintype.linearCombination_apply,Function.comp_apply,Submodule.coe_sum,
        SetLike.val_smul,show ∀ x, ((jacobian L B c).rangeRestrict x).val = jacobian L B c x from fun _ => rfl,corner,map_sum,map_smul] using h
    exact funext fun i => (by decide : Function.Injective sign) (congrFun eq i)
  have u : Set.range f ⊆ eval d L B '' {x | legal x} := by
    rintro _ ⟨s,rfl⟩
    exact ⟨_,g s,rfl⟩
  have a := Set.ncard_le_ncard u ((Set.toFinite _).image _)
  simpa [Set.ncard_range_of_injective inject,Nat.card_eq_fintype_card,Fintype.card_fun] using a

theorem allowed (b s : I → Bool) :
    legal ((fun _ => (0,1)) + corner (fun i => axis i (b i)) s) := by
  intro i
  have t : corner (fun j => axis j (b j)) s i = sign (s i) • axis i (b i) i := by
    rw [corner,Finset.sum_apply,sum_eq_single i]
    · rfl
    · intro j _ n
      cases b j <;> simp [axis,horizontal,upright,Ne.symm n]
    · simp
  rw [Pi.add_apply,t]
  cases a : b i <;> cases u : s i <;> simp [axis,horizontal,upright,sign] <;> decide

end Mettapedia.Combinatorics.WitnessRigidity.Cross.Ternary
