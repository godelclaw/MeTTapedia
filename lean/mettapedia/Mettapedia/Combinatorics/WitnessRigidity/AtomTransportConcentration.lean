import Mettapedia.Combinatorics.WitnessRigidity.AtomTransportDistance
import Mettapedia.Combinatorics.WitnessRigidity.AtomTransportSum

/-!
# Near-maximal saving forces a large point mass on the last layer
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.AtomTransport
open Finset JointTest TreeTransport UniformTransport ForestTransport ObservationLaw LayerTransport
open scoped Classical


variable {n : ℕ} {p q : World n → ℝ}

def loss (p q : World n → ℝ) := 2 - saving (tariff n) p q

theorem private_cost (hp : Law p) (hq : Law q) :
    fee p q 0 + fee p q 1 ≤ loss p q ∧
    2 * (fee p q 0 + fee p q 1 + fee p q 2) ≤ 3 * loss p q := by
  have hd (i) : UnitPrice (tariff n i) := unit_miss (read n i) (read n i)
  have he := by_agreement hp hq hd
  norm_num [ForestTransport.separate,Fin.sum_univ_three] at he
  have hh := choose_one hp hq hd 2
  norm_num at hh
  unfold loss fee
  rw [saving_formula,Fin.sum_univ_three] at he ⊢
  constructor <;> linarith

theorem loss_nn (hp : Law p) (hq : Law q) : 0 ≤ loss p q := by
  have hd (i) : UnitPrice (tariff n i) := unit_miss (read n i) (read n i)
  have he := maximum hp hq hd
  norm_num at he
  exact sub_nonneg.mpr he

theorem top_charge (hp : Law p) (hq : Law q) :
    2 ≤ 6 * tip p q (Fin.last n) + 12 * loss p q := by
  obtain ⟨hl,hr⟩ := private_cost hp hq
  have hh : 2 - loss p q ≤ ∑ z, |p z - q z| := by
    simpa [loss,tariff] using saving_distance (read n) hp hq
  linarith [charges hp hq]

def point (n : ℕ) (b : Bool) : World n := (Fin.last n,b,2)

theorem peak (hp : Law p) (hq : Law q) :
    ∃ b, 1 ≤ 6 * (max (p (point n b)) (q (point n b)) + loss p q) := by
  have he (b) : |change p q (Fin.last n) b 2| ≤ max (p (point n b)) (q (point n b)) := by
    change |p (point n b) - q (point n b)| ≤ _
    exact abs_le.mpr ⟨by linarith [hp.nn (point n b),le_max_right (p (point n b)) (q (point n b))],
      (sub_le_self _ (hq.nn _)).trans (le_max_left _ _)⟩
  by_contra! h
  have hh := top_charge hp hq
  unfold tip at hh
  linarith [he true,he false,h true,h false]

end Mettapedia.Combinatorics.WitnessRigidity.AtomTransport
