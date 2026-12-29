import Mettapedia.Combinatorics.WitnessRigidity.FiniteCouplingLoss

/-!
# Fitting a sorted count on at most one hundred independent coordinates
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FiniteCoupling
open Finset Real Concentration ReadProduct
open scoped Classical BigOperators

noncomputable section

variable {I X : Type*} [Fintype I] [Fintype X] [Nonempty X]
variable {P : X → Prop} {S T : Finset I} {i : I} {p q : ℝ}

abbrev Symbol := Fin 21 ⊕ Fin 1817
abbrev Word (I : Type*) := I → Symbol

def active : Symbol → Prop
  | .inl _ => True
  | .inr _ => False

def rate : ℝ := 21/1838
def off : ℝ := 1-rate

theorem rate_eq : prob active = rate := by
  rw [prob,Fintype.expect_eq_sum_div_card,Fintype.sum_sum_type]
  simp [Symbol,active,rate]

theorem off_pos : 0 < off := by norm_num [off,rate]

theorem off_le : off ≤ 1 := by norm_num [off,rate]

theorem capacity100 {m : ℕ} (hm : m ≤ 100) : off ≤ (2*off + m*rate)*off^m := by
  apply enough_down (by norm_num [rate]) off_pos.le (by unfold off;ring) _ hm
  norm_num [rate,off]

theorem extract (hm : S.card ≤ 100) :
    ∃ σ : Equiv.Perm (Word I),
      selected (fun x => count active S x = 0) (fun x => count active S x) σ =
        min (S.card*rate) (S.card*rate-1+2*off^S.card) := by
  have he := match_count (P := active) (S := S)
    (by rw [rate_eq];exact off_pos) (by rw [rate_eq];exact capacity100 hm)
  rwa [rate_eq] at he

theorem projected_loss {m b : ℕ} (hm : m+b = 100) :
    77637/100000 - 13055/1000000*b ≤
      min (m*rate) (m*rate-1+2*off^m) * off^b := by
  have hh : (77637:ℝ)/100000 ≤ 100*rate - 1 + 2*off^100 := by norm_num [off,rate]
  have hc : 100*rate^2 ≤ 13055/1000000 := by norm_num [rate]
  have ht := lost (by norm_num [rate] : 0 ≤ rate) off_pos.le (by unfold off;ring)
    (by norm_num [rate]) (by norm_num [off,rate]) hm
  norm_num only [Nat.cast_ofNat] at ht
  exact (sub_le_sub hh (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg b))).trans ht

end

end Mettapedia.Combinatorics.WitnessRigidity.FiniteCoupling
