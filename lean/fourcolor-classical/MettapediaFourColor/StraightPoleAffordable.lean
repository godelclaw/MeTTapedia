import MettapediaFourColor.StraightPoleTightSix
import MettapediaFourColor.StraightPoleSubset

/-!
# The allowance at an isolated large vertex is at most twenty
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

variable [Fintype W] (geo : WheelGeometricDomain.Data R) {v w p q r : W}

open Port.Height.Flood

attribute [local instance] Classical.propDecidable

variable {a b z t : W}

variable {c d u : W}


def fortyFee (m : ℕ) := min 20 (allowanceAt m)

theorem fortyFee_anti {m n : ℕ} (h : m ≤ n) : fortyFee n ≤ fortyFee m :=
  min_le_min le_rfl (allowance_anti h)

def fairBill (G : SimpleGraph W) (s : Finset W) :=
  ∑ v ∈ s, fortyFee (links G s v).card

def Affordable (G : SimpleGraph W) [G.LocallyFinite] :=
  ∀ s ⊆ LargeFaces G, fairBill G s < 120

theorem Affordable.of_within (h : WithinBudget G) : Affordable G := by
  intro s sub
  exact lt_of_le_of_lt (Finset.sum_le_sum (fun _ _ => min_le_right _ _)) (h s sub)

include geo in
theorem fortyFee_needed (h : Guards R) : 120 ≤ fairBill G (LargeFaces G) := by
  have cap := save_budget geo h.cov h.balance
  have total : (∑ i ∈ LargeFaces G, 60) ≤ fairBill G (LargeFaces G) +
      (∑ i ∈ LargeFaces G, saved G i) := by
    rw [fairBill,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro v m
    have eq : links G (LargeFaces G) v = (G.neighborFinset v).filter (fun z => 7 ≤ G.degree z) := by
      ext x
      simp [links,LargeFaces,and_comm]
    have big : 7 ≤ G.degree v := (Finset.mem_filter.mp m).2
    have a := forty_point geo h big
    have b := forty_quota geo h big
    rw [eq,← largeDegree]
    unfold fortyFee allowanceAt
    omega
  rw [Finset.sum_const,smul_eq_mul,Nat.mul_comm] at total
  omega

theorem affordable_six (few : (LargeFaces G).card ≤ 6)
    (pair : (LargeFaces G).card = 6 → ∃ x ∈ LargeFaces G, 2 ≤ (links G (LargeFaces G) x).card) :
    Affordable G := by
  intro s sub
  have cmp (i) (_ : i ∈ s) : fortyFee (links G s i).card ≤ 20 := min_le_left _ _
  have top : (∑ _i ∈ s, 20) = s.card * 20 := by rw [Finset.sum_const,smul_eq_mul]
  have size := Finset.card_le_card sub
  have b := Finset.sum_le_sum cmp
  unfold fairBill
  by_contra! no
  have e : s = LargeFaces G := Finset.eq_of_subset_of_card_le sub (by omega)
  have hits := (Finset.sum_eq_sum_iff_of_le cmp).mp (by omega)
  subst s
  obtain ⟨i,m,h⟩ := pair (by omega)
  have low := fortyFee_anti h
  rw [hits i m] at low
  exact (by decide : ¬20 ≤ fortyFee 2) low

end
end FourColor.Augment.Local.Straight.Surround
