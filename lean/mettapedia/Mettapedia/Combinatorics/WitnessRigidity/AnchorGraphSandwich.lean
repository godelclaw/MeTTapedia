import Mettapedia.Combinatorics.WitnessRigidity.AnchorGraphDual

/-!
# Exact quadratic optima at every length from two complementary certificates
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorGraph
open Finset CrossRead
open scoped Classical

noncomputable section

open scoped BigOperators

variable {Y M A K : Type*} [Fintype M] {R : Y → Y → Prop}
variable {c : M → ℤ} {u : M → Y → ℤ} {o : M} {D : ℤ}

variable [Fintype Y] {H : Y → Y → ℝ}

def Sharp (R : Y → Y → Prop) (a b : ℝ) :=
  (∀ H, Fits R H → b * entries H ≤ a * trace H) ∧
   ∃ H, Fits R H ∧ (∀ y z, H y z = H z y) ∧ 0 < trace H ∧ b * entries H = a * trace H

omit [Fintype Y] in
theorem symmetric (c : M → ℤ) (u : M → Y → ℤ) (y z : Y) :
    Gram c u y z = Gram c u z y := by
  unfold Gram form
  congr 1
  apply sum_congr rfl
  intro m _
  ring

theorem Sharp.reduce {a b k : ℝ} (h : Sharp R (a*k) (b*k)) (hk : 0 < k) : Sharp R a b := by
  obtain ⟨hl,H,hp,hs,ht,he⟩ := h
  refine ⟨fun B hb => le_of_mul_le_mul_left ?_ hk,H,hp,hs,ht,mul_left_cancel₀ hk.ne' ?_⟩
  · rw [← mul_assoc,← mul_assoc,mul_comm k b,mul_comm k a]
    exact hl B hb
  rw [← mul_assoc,← mul_assoc,mul_comm k b,mul_comm k a]
  exact he

theorem Certificate.sharp [Nonempty Y] {T : Type*} [Fintype T]
    {d : T → ℤ} {v : T → Y → ℤ} {p : T} {E : ℤ}
    (h : Certificate R c u o D) (hh : Certificate (Opposite R) d v p E)
    (hd : 0 < D) (hb : c o * Fintype.card Y * d p = D * E)
    (A : Type*) [Fintype A] :
    Sharp (Power A R) ((E : ℝ) ^ Fintype.card A) ((d p : ℝ) ^ Fintype.card A) := by
  have hc : Certificate (Power A R) _ _ _ _ := h.compose
  refine ⟨fun _ hf => hh.dual hf,_,hc.fits,symmetric _ _,?_,le_antisymm (hh.dual hc.fits) ?_⟩
  · rw [hc.diag]
    have hn : (0 : ℝ) < Fintype.card (A → Y) := by exact_mod_cast Fintype.card_pos
    exact mul_pos hn (by exact_mod_cast pow_pos hd _)
  have he : (c o : ℝ) * Fintype.card Y * d p = (D : ℝ) * E := by exact_mod_cast hb
  have hl := mul_le_mul_of_nonneg_left hc.primal
    (pow_nonneg (by exact_mod_cast hh.nonnegative p : (0 : ℝ) ≤ d p) (Fintype.card A))
  refine le_trans (le_of_eq ?_) hl
  simp only [hc.diag,weight,prod_const,card_univ,Int.cast_pow,Fintype.card_fun,Nat.cast_pow]
  simp_rw [← mul_pow]
  congr 1
  linear_combination -(Fintype.card Y : ℝ) * he

end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorGraph
