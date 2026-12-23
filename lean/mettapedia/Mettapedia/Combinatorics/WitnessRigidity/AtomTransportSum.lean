import Mettapedia.Combinatorics.WitnessRigidity.AtomTransportStep

/-!
# The accumulated error has a bound independent of the number of layers
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.AtomTransport
open Finset JointTest TreeTransport UniformTransport ForestTransport ObservationLaw LayerTransport
open scoped Classical


variable {n : ℕ}

theorem telescope (a r : Level n → ℝ) (s : Fin n → ℝ)
    (ha : 0 ≤ a 0)
    (h : ∀ i : Fin n, 2 * a i.castSucc ≤ a i.succ + r i.castSucc + s i) :
    ∑ i, a i ≤ 2 * a (Fin.last n) - r (Fin.last n) + ∑ i, r i + ∑ i, s i := by
  have hh := sum_le_sum (s := univ) (fun i _ => h i)
  rw [← mul_sum,sum_add_distrib,sum_add_distrib] at hh
  linarith [Fin.sum_univ_succ a,Fin.sum_univ_castSucc a,Fin.sum_univ_castSucc r]

theorem budget_change (p q : World n → ℝ) :
    ∑ z, |p z - q z| ≤
      6 * tip p q (Fin.last n) - 3 * noise p q (Fin.last n) +
        4 * (∑ l, noise p q l) + 3 * ∑ i, ∑ b, linkErr p q i b := by
  have hu := telescope (tip p q) (noise p q) (fun i => ∑ b, linkErr p q i b)
    (add_nonneg (abs_nonneg _) (abs_nonneg _)) (growth p q)
  have he := sum_le_sum (s := univ) (fun l _ => layer p q l)
  rw [sum_add_distrib,← mul_sum] at he
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type (α₁ := Bool)]
  change (∑ l, ∑ b, ∑ x, |change p q l b x|) ≤ _
  linarith

def fee (p q : World n → ℝ) (i : Fin 3) := value p q (tariff n i)

variable {p q : World n → ℝ}

theorem charges (hp : Law p) (hq : Law q) :
    ∑ z, |p z - q z| ≤
      6 * tip p q (Fin.last n) + 8 * (fee p q 0 + fee p q 1) + 6 * fee p q 2 := by
  have h₀ : (∑ l, ∑ x, shiftErr p q 1 l x) ≤ 2 * fee p q 0 := shift_bound hp hq 1
  have h₁ : (∑ l, ∑ x, shiftErr p q 2 l x) ≤ 2 * fee p q 1 := shift_bound hp hq 2
  have h₂ : (∑ i, ∑ b, linkErr p q i b) ≤ 2 * fee p q 2 := link_bound hp hq
  have hu := budget_change p q
  have hn := noise_nn p q (Fin.last n)
  simp only [noise,sum_add_distrib] at hu hn
  linarith

end Mettapedia.Combinatorics.WitnessRigidity.AtomTransport
