import Mettapedia.Combinatorics.WitnessRigidity.LabelBank
import Mettapedia.Combinatorics.WitnessRigidity.AdviceExceptional

/-!
# Uniform template choice and the simultaneous deletion count
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AdviceChannel
open Finset CrossRead CrossMass SkipLaw SkipTrace SkipProgram PercentRead LabelCover
open scoped Classical

noncomputable section

def flat (Ω : Type*) [Fintype Ω] (_ : Ω) : ℝ := 1 / Fintype.card Ω

theorem flat_law (Ω : Type*) [Fintype Ω] [Nonempty Ω] : Distribution (flat Ω) := by
  have hc : 0 < (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos
  refine ⟨fun _ => (one_div_pos.mpr hc).le,?_⟩
  rw [show (∑ w, flat Ω w) = ∑ _ : Ω, 1 / (Fintype.card Ω : ℝ) by rfl,
    sum_const,card_univ,nsmul_eq_mul,mul_one_div_cancel hc.ne']

theorem flat_bulk {Ω : Type*} [Fintype Ω] (P : Ω → Prop) :
    bulk (flat Ω) P = ((∑ w, tick (P w) : ℕ) : ℝ) / Fintype.card Ω := by
  rw [Nat.cast_sum,div_eq_mul_inv,sum_mul]
  exact sum_congr rfl fun w _ => by by_cases h : P w <;> simp [keep,flat,h,div_eq_mul_inv]

theorem flat_loss {Ω Z L K : Type*} [Fintype Ω] [Fintype Z] [Fintype L] [Fintype K]
    [Nonempty Ω] [Nonempty Z] {g : Ω → Z → L} {t : ℕ}
    (h : Regular g t) (ht : 0 < t) (F : K → Finset Z) :
    bulk (flat (Ω × Z)) (fun w => ¬ Complete (g w.1) F w.2) ≤
      ((Fintype.card K * Fintype.card L * t : ℕ) : ℝ) / Fintype.card Z := by
  have he := complete_loss h ht F
  have ho : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have hz : (0 : ℝ) < Fintype.card Z := by exact_mod_cast Fintype.card_pos
  rw [flat_bulk,Fintype.card_prod,Nat.cast_mul,div_mul_eq_div_div]
  apply div_le_div_of_nonneg_right _ hz.le
  rw [div_le_iff₀ ho,mul_comm _ (Fintype.card Ω : ℝ)]
  exact_mod_cast he

def loss (k q n : ℕ) : ℝ := ((k * q * (q-1) : ℕ) : ℝ) / 2^n

theorem affine_loss {Y L K : Type*} [Fintype Y] [AddCommGroup L] [Fintype L] [Fintype K]
    (hq : 2 ≤ Fintype.card L) (F : K → Finset (Bits Y)) :
    bulk (flat (Seed Y L × Bits Y)) (fun w => ¬ Complete (label w.1) F w.2) ≤
      loss (Fintype.card K) (Fintype.card L) (Fintype.card Y) := by
  have he := flat_loss (regular (I := Y) (L := L)) (by omega) F
  simpa only [Bits,Fintype.card_fun,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat,loss] using he

end

end Mettapedia.Combinatorics.WitnessRigidity.AdviceChannel
