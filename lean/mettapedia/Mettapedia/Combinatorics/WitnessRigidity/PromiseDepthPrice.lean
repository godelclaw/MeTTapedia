import Mettapedia.Combinatorics.WitnessRigidity.PromiseDepthRandom

/-!
# Multiplicative prices of residual literals under random restrictions
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PromiseDepth
open Finset CrossRead CrossMass Concentration Real
open scoped Classical

noncomputable section

variable {I W K : Type*} {s q t : Pins I} {x : Bits I} {i : I} {b : Bool}

variable [Fintype I] [DecidableEq I]

variable {α β p a c r δ : ℝ} {ν : Option Bool → ℝ}

/-- A positive free literal incurs both the positive-width price and
the cost of fixing a site. Every free negative literal incurs only the
second cost. A contradictory coordinate eliminates the term. -/
def factor (a c : ℝ) : Option Bool → Option Bool → ℝ
  | none, _ => 1
  | some true, none => a*c
  | some false, none => c
  | some b, some d => hit (d = b)

def price (a c : ℝ) (s t : Pins I) := ∏ i, factor a c (t i) (s i)

structure Tariff (α β a c : ℝ) : Prop where
  left : 0 ≤ α
  right : 0 ≤ β
  sum : α+β ≤ 1
  pos : 1 ≤ a
  cost : 1 ≤ c
  fixedTrue : (1-α-β)*(a*c)+β ≤ 1
  fixedFalse : (1-α-β)*c+α ≤ 1

theorem Tariff.law (h : Tariff α β a c) :
    Distribution (random I (pins α β)) :=
  PromiseDepth.law fun _ => pins_law h.left h.right h.sum

theorem factor_nonneg (ha : 1 ≤ a) (hc : 1 ≤ c) (u v : Option Bool) :
    0 ≤ factor a c u v := by
  cases u with
  | none => exact zero_le_one
  | some b =>
    cases v with
    | none => cases b <;> simp only [factor] <;> positivity
    | some d => cases b <;> exact hit_nonneg _

omit [DecidableEq I] in
theorem price_nonneg (ha : 1 ≤ a) (hc : 1 ≤ c) (s t : Pins I) :
    0 ≤ price a c s t := prod_nonneg (fun _ _ => factor_nonneg ha hc _ _)

theorem Tariff.budget (h : Tariff α β a c) (t : Option Bool) :
    mean (pins α β) (factor a c t) ≤ 1 := by
  cases t with
  | none => exact (mean_const (pins_law h.left h.right h.sum) 1).le
  | some b =>
    rw [mean,Fintype.sum_option]
    cases b
    · simpa [factor,pins] using h.fixedFalse
    · simpa [factor,pins] using h.fixedTrue

theorem Tariff.estimate (h : Tariff α β a c) (t : Pins I) :
    mean (random I (pins α β)) (fun s => price a c s t) ≤ 1 := by
  unfold random price
  rw [product_mean (fun _ : I => pins α β) (fun i => factor a c (t i))]
  apply prod_le_one₀
  · exact fun i _ => sum_nonneg fun u _ =>
      mul_nonneg ((pins_law h.left h.right h.sum).pos u) (factor_nonneg h.pos h.cost _ _)
  exact fun i _ => h.budget _

theorem price_live (h : Live s t) (a c : ℝ) :
    price a c s t = a^width s t * c^(fresh s t).card := by
  have he (i : I) : factor a c (t i) (s i) =
      (if i ∈ positive s t then a else 1) * (if i ∈ fresh s t then c else 1) := by
    cases ht : t i with
    | none => simp [factor,ht]
    | some b =>
      cases hs : s i with
      | none => cases b <;> simp [factor,ht,hs]
      | some d => simp [factor,ht,hs,h.agree hs ht]
  unfold price width
  simp_rw [he]
  rw [prod_mul_distrib,prod_ite_mem_eq _ (fun _ => a),prod_ite_mem_eq _ (fun _ => c),
    prod_const,prod_const]

end

end Mettapedia.Combinatorics.WitnessRigidity.PromiseDepth
