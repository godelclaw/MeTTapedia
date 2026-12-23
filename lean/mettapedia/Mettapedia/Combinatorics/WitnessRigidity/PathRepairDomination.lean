import Mettapedia.Combinatorics.WitnessRigidity.PathRepairClip

/-!
# The contraction can enlarge both retained lists pointwise
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.PathRepair
open Finset
open scoped Classical
open JointTest LayerTransport DiagonalRepair ObservationLaw
variable {n m k b h : ℕ} {u v : DiagonalRepair.State n} {x y : Clock}


theorem saturate (hk : 0 < k) (hu : Feasible k u)
    (hx : Encodes (entries n*k) u x) (l : Level n) (a : Bool) (t : Fin 3) :
    u.1 (l,a,t) ≤ inventory k (clip x) false (l,a,t) ∧
    u.2 (l,a,t) ≤ inventory k (clip x) true (l,a,t) := by
  let m := entries n*k
  have hh (r : World n → ℝ) (b : Bool) (hr : r (l,a,t) ≤ source n b (l,a,t)) :
      (m:ℝ)*r (l,a,t) ≤ (supply k b (l,a,t):ℝ) :=
    (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg _)).trans_eq (source_size ..)
  have hl := hh u.1 false (hu.left _).2
  have hr := hh u.2 true (hu.right _).2
  have he := hx l a t
  rw [← mul_le_mul_iff_right₀ (size n hk),exact_inventory hk]
  refine ⟨?_,?_⟩
  all_goals
    try rw [← mul_le_mul_iff_right₀ (size n hk),exact_inventory hk]
    dsimp [m] at hl hr
    by_cases h : l = 0
    · subst l
      cases a <;> simp only [supply,stock,clip,change,Fin.val_zero,↓reduceIte,
        Bool.false_eq_true,Bool.true_eq_false,Int.cast_sub,Int.cast_max,Int.cast_zero] at hl hr he ⊢
      all_goals rcases le_total (0:ℝ) (x 0:ℝ) with h|h
      all_goals first | rw [max_eq_left h] | rw [max_eq_right h] | skip
      all_goals linarith
    have hc : (x l.val:ℝ) ≤ clip x l.val := Int.cast_le.mpr (le_max_right ..)
    cases a <;> simp only [supply,stock,change,h,↓reduceIte,Bool.false_eq_true,
      Bool.true_eq_false,Int.cast_zero] at hl hr he ⊢ <;> linarith

theorem dominates (hk : 0 < k) (hu : Feasible k u)
    (hx : Encodes (entries n*k) u x) : u ≤ realize n k (clip x) :=
  ⟨fun z => (saturate hk hu hx z.1 z.2.1 z.2.2).1,
   fun z => (saturate hk hu hx z.1 z.2.1 z.2.2).2⟩

end Mettapedia.Combinatorics.WitnessRigidity.PathRepair
