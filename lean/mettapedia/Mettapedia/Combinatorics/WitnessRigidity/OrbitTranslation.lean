import Mettapedia.Combinatorics.WitnessRigidity.OrbitSlice
import Mettapedia.Combinatorics.WitnessRigidity.OrbitExponent

/-!
# Image size on a slice where the measurement is fixed
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Orbit
open Finset Module Cross Cross.Ternary
variable {I Y Z : Type*} [AddCommGroup Y] [Module F Y] [AddCommGroup Z] [Module F Z]
  {d : Y} {L : Word I →ₗ[F] Y} {B : Word I →ₗ[F] Word I →ₗ[F] Y}
  {c : Word I} {M : Word I →ₗ[F] Z}

open Real

theorem translate (d : Y) (L : Word I →ₗ[F] Y) (B : Word I →ₗ[F] Word I →ₗ[F] Y)
    (c : Word I) (E : Z →ₗ[F] Word I)
    (inj : Function.Injective (fun x => jacobian L B c (E x))) :
    Regular (fun x => eval d L B (c + E x)) (fun x y => crossTerm B (E x) (E y)) := by
  constructor
  · intro x y
    simp only [map_add,map_zero,add_zero,Ternary.expand,crossTerm,LinearMap.add_apply]
    abel
  · intro x y z
    simp only [crossTerm,map_sub,LinearMap.sub_apply]
    abel
  · intro x y
    exact add_comm _ _
  · intro x y e
    have r (x) : eval d L B (c+E x) - eval d L B (c+E (-x)) = -(jacobian L B c (E x)) := by
      rw [map_neg,← sub_eq_add_neg,← Tally.difference]
      abel
    apply inj
    dsimp only at e
    rwa [r,r,neg_inj] at e

theorem slope : 0 ≤ 2 - √2 := by
  have t := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  nlinarith

theorem flat [Fintype Z] [DecidableEq Y] (d : Y)
    (L : Word I →ₗ[F] Y) (B : Word I →ₗ[F] Word I →ₗ[F] Y)
    (c : Word I) (E : Z →ₗ[F] Word I)
    (inj : Function.Injective (fun x => jacobian L B c (E x))) :
    (2 - √2) * (finrank F Z * log 3) ≤
      log #(univ.image (fun x => eval d L B (c + E x))) := by
  have S : GroupSet (univ : Finset Z) := ⟨mem_univ _,fun _ _ _ _ => mem_univ _⟩
  have t := (translate d L B c E inj).bound S
  rw [card_univ,Module.card_eq_pow_finrank (K := F),ZMod.card,Nat.cast_pow,
    Nat.cast_ofNat,log_pow] at t
  exact t

variable [Fintype I] [DecidableEq Y]

theorem on_slice (p : OnSlice d L B M c) (g : signs c) (G : Finset (Word I))
    (cover : ∀ x, legal x → M x = M c → x ∈ G) :
    (2 - √2) * (((Fintype.card I - finrank F M.range : ℕ) : ℝ) * log 3) ≤
      log #(G.image (eval d L B)) := by
  classical
  obtain ⟨U,E,w,a,i⟩ := measured p g
  let W := univ.image (fun x => eval d L B (c + E x))
  have sub : W ⊆ G.image (eval d L B) := by
    intro y t
    obtain ⟨x,_,rfl⟩ := mem_image.mp t
    exact mem_image_of_mem _ (cover _ (a x).1 (a x).2)
  have size : 0 < #W := card_pos.mpr ⟨_,mem_image_of_mem _ (mem_univ (0 : U))⟩
  refine le_trans ?_ ((flat d L B c E i).trans (log_le_log (by exact_mod_cast size)
    (by exact_mod_cast card_le_card sub)))
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (by exact_mod_cast w) (log_nonneg (by norm_num))) slope

end Mettapedia.Combinatorics.WitnessRigidity.Orbit
