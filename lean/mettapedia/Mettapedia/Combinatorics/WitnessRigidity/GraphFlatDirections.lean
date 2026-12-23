import Mettapedia.Combinatorics.WitnessRigidity.GraphFlatCollision

/-!
# Summing the vertical kernel sizes over the sign cube
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.GraphFlat
open scoped Classical
open Finset Module Cross Cross.Ternary
variable {I J Y : Type*} [AddCommGroup Y] [Module F Y]

variable {M : Family I J Y}

theorem vertical_affine (h : Midpoint M) : Pencil.Affine (vertical M) := by
  intro s t c
  rcases (by decide : ∀ a : F, a = 0 ∨ a = 1 ∨ a = 2) c with rfl|rfl|rfl
  · rw [zero_smul,add_zero,zero_smul,add_zero]
  · rw [one_smul,add_sub_cancel,one_smul,add_sub_cancel]
  have z : s + (2:F) • (t-s) = Pencil.middle s t := by
    unfold Pencil.middle
    rw [show (2 : F)⁻¹ = 2 from inv_eq_of_mul_eq_one_right (by decide)]
    funext i
    exact (by decide : ∀ a b : F, a + (2:F) • (b-a) = (2:F) • (a+b)) (s i) (t i)
  rw [z]
  apply LinearMap.ext
  intro y
  have v := LinearMap.congr_fun (h s t) (y,(0 : Vec J))
  rw [LinearMap.smul_apply,LinearMap.add_apply,show (2 : F) = -1 by decide,neg_one_smul] at v
  rw [LinearMap.add_apply,LinearMap.smul_apply,LinearMap.sub_apply,show (2 : F) = -1 by decide,
    neg_one_smul]
  change M (Pencil.middle s t) (y,0) = M s (y,0) + -(M t (y,0)-M s (y,0))
  rw [neg_eq_iff_eq_neg.mp v]
  have q : M s (y,0) + M s (y,0) = -M s (y,0) := by
    rw [← two_smul F,show (2 : F) = -1 by decide,neg_one_smul]
  linear_combination (norm := abel) -q

theorem vertical_support (g : Kernel M) : Pencil.Supported (vertical M) :=
  fun t d e => (g t d 0 e).2

variable [Fintype I] [DecidableEq I]

theorem sum_directions (h : Midpoint M) (g : Kernel M) :
    (∑ t, #(directions M t)) ≤ 18 ^ Fintype.card I := by
  let _ : NeZero (2 : F) := ⟨by decide⟩
  let R := Pencil.allowed sign (vertical M)
  have cut : ∑ d, #(Pencil.box (R d)) ≤ 6 ^ Fintype.card I := by
    have e := Pencil.limits R (fun _ x => @ite ℕ (x = 0) (Classical.propDecidable _) (Fintype.card Bool ^ 2) 1)
      (fun d i => Pencil.allowed_size (vertical_support g) (vertical_affine h)
        Pencil.sign_width d i)
    simpa only [Pencil.cost,prod_const,card_univ,ZMod.card,Fintype.card_bool,show (2 : ℕ)^2 + (3-1)*1 = 6 by decide] using e
  rw [show (18:ℕ) = 3*6 by decide,mul_pow]
  have w : 3 ^ Fintype.card I = #(univ : Finset (Vec I)) := by
    rw [card_univ, Fintype.card_fun,ZMod.card]
  rw [w,← smul_eq_mul,← sum_const]
  unfold Tag
  rw [Fintype.sum_prod_type]
  apply sum_le_sum
  intro v _
  apply le_trans _ cut
  simp only [directions,card_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro d _
  rw [← card_filter]
  apply card_le_card
  intro p hp
  apply Pencil.inside
  intro i
  simp only [R,Pencil.allowed,mem_filter]
  refine ⟨mem_univ _,Pencil.middle (left (v,p)) (right (v,p)),(mem_filter.mp hp).2,?_⟩
  exact (congrFun (Pencil.twice_middle (left (v,p)) (right (v,p))) i).symm

end Mettapedia.Combinatorics.WitnessRigidity.GraphFlat
