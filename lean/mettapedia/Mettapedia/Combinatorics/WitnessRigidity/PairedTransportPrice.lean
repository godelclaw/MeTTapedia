import Mettapedia.Combinatorics.WitnessRigidity.PairedTransportCharge

/-!
# Combining the two private matchings per observer with a common lower bound
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.PairedTransport
open Finset JointTest TreeTransport UniformTransport ForestTransport
open scoped Classical


variable {I X : Type*} [Fintype I] [Fintype X]

theorem dual {p q : X → ℝ} (hp : Law p) (hq : Law q) {c : X → X → ℝ} {a : ℝ} {w : X → ℝ}
    (h : ∀ x y, 0 < p x → 0 < q y → a - w x - w y ≤ c x y) :
    a - mean p w - mean q w ≤ value p q c := by
  obtain ⟨π,hπ,he⟩ := attained hp hq c
  rw [← he,← hπ.left w,← hπ.right w,← mean_const (hπ.law hp) a,← mean_sub,← mean_sub]
  apply sum_le_sum
  rintro ⟨x,y⟩ _
  rcases (hπ.nn (x,y)).eq_or_lt with hl|hl
  · simp [← hl]
  exact mul_le_mul_of_nonneg_left
    (h x y (hl.trans_le (hπ.le_row _ _)) (hl.trans_le (hπ.le_col _ _))) hl.le

variable {σ : Palette I X} {a b u v : Finset X}

theorem combined [Nonempty I] (h : Simple σ) (hs : (group a v).Nonempty)
    (ht : (group a v).card = (group b u).card) (hu : nb σ a ⊆ u) (hv : nb σ b ⊆ v)
    (hd : Disjoint u v) :
    (Fintype.card I - 1 : ℝ) * (a.card + (b.card : ℝ)) ≤
      ((group a v).card : ℝ) * saving (views σ) (uniform (group a v)) (uniform (group b u)) := by
  have hn := card_pos.mp (ht ▸ card_pos.mpr hs : 0 < (group b u).card)
  have hc := dual (uniform_law hs) (uniform_law hn)
    (c := price (views σ)) (w := center) (a := (Fintype.card I : ℝ))
    (fun x y hx hy => h.charge (different hu hv hd) hd x y
      (uniform_pos.mp hx) (uniform_pos.mp hy))
  have hl := mul_le_mul_of_nonneg_left hc (show (0:ℝ) ≤ (group a v).card by positivity)
  have hh : ((group a v).card : ℝ) * mean (uniform (group b u)) center = b.card := by
    rw [ht,centers]
  rw [mul_sub,mul_sub,centers,hh] at hl
  have hp := sum_le_sum (s := univ) (fun i _ => one_reading hs ht hu hv i)
  rw [← mul_sum,sum_const,card_univ,nsmul_eq_mul] at hp
  rw [saving_formula,mul_sub]
  linarith

end Mettapedia.Combinatorics.WitnessRigidity.PairedTransport
