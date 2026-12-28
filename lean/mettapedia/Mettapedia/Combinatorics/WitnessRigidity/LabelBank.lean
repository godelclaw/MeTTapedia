import Mettapedia.Combinatorics.WitnessRigidity.LabelList

/-!
# A fixed finite family of restrictions chosen before the filters
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LabelCover
open Finset CrossRead
open scoped Classical

noncomputable section

variable {Ω Y L K : Type*} [Fintype Ω] [Nonempty Ω] [Fintype Y] [Fintype L] [Fintype K]

omit [Nonempty Ω] in
theorem complete_loss {g : Ω → Y → L} {t : ℕ} (h : Regular g t) (ht : 0 < t)
    (F : K → Finset Y) :
    (∑ p : Ω × Y, tick (¬ Complete (g p.1) F p.2)) ≤
      Fintype.card Ω * (Fintype.card K * Fintype.card L * t) := by
  have hh := total_loss h ht univ (fun j : K × L => F j.1) Prod.snd
  rw [Fintype.card_prod] at hh
  rw [Fintype.sum_prod_type]
  simp only [complete_iff]
  exact hh

variable [Nonempty Y]

omit [Nonempty Ω] [Nonempty Y] in
theorem frequent_complete {g : Ω → Y → L} {t : ℕ} (h : Regular g t) (ht : 0 < t)
    (hr : 2 * (Fintype.card K * Fintype.card L * t) ≤ Fintype.card Y) :
    Frequent (fun (F : K → Finset Y) (p : Ω × Y) => Complete (g p.1) F p.2) univ := by
  intro F _
  have hb := complete_loss h ht F
  have hf := Nat.mul_le_mul_left (Fintype.card Ω) hr
  have he (p : Ω × Y) :
      tick (Complete (g p.1) F p.2) + tick (¬ Complete (g p.1) F p.2) = 1 := by
    by_cases h : Complete (g p.1) F p.2 <;> simp [h]
  have hs := sum_congr (s₁ := univ) rfl (fun p _ => he p)
  rw [sum_add_distrib,sum_const,card_univ,smul_eq_mul,mul_one,Fintype.card_prod] at hs
  rw [Fintype.card_prod]
  rw [← mul_assoc, mul_comm _ 2, mul_assoc] at hf
  dsimp only
  omega

def count (k m : ℕ) := 8*(m*k+1)

/-- The list of pairs is simultaneous over all filter families on the
given witness domain. Its length is polynomial in the domain cardinality
and number of filters. The map family itself need not have polynomial size. -/
theorem precommit {g : Ω → Y → L} {t : ℕ} (h : Regular g t) (ht : 0 < t)
    (hr : 2 * (Fintype.card K * Fintype.card L * t) ≤ Fintype.card Y) :
    ∃ B : Fin (count (Fintype.card K) (Fintype.card Y)) → Ω × Y,
      ∀ F : K → Finset Y, ∃ i, Complete (g (B i).1) F (B i).2 := by
  have hu : (univ : Finset (K → Finset Y)).card ≤ 2^(Fintype.card Y * Fintype.card K) := by
    simp [pow_mul]
  obtain ⟨B,hB⟩ := simultaneous hu (frequent_complete h ht hr)
  exact ⟨B,fun F => hB F (mem_univ F)⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.LabelCover
