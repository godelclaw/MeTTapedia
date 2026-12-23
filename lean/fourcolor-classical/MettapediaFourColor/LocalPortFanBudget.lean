import MettapediaFourColor.CurvatureSixStarSupply

/-!
# An exact count of the spare incidences

Every five uses one place on a high vertex, and every high vertex
needs two neighbours which are not fives. Count the spare places
on both sides. A five touching several high vertices pays for each
additional incidence.
-/
namespace FourColor.Augment.Local.Port.Wheel
open SimpleGraph CurvatureSixStarSupply
noncomputable section
namespace Budget
variable {V : Type} [Fintype V] (G : SimpleGraph V) [G.LocallyFinite]

def other (x : V) : ℕ := by
  classical
  exact G.degree x - ((fives G).filter (fun y => G.Adj x y)).card

def contacts (y : V) : ℕ := by
  classical
  exact ((high G).filter (fun x => G.Adj x y)).card

theorem row (x : V) :
    other G x = ((G.neighborFinset x).filter (fun y => G.degree y ≠ 5)).card := by
  classical
  have eq : ((fives G).filter (fun y => G.Adj x y)) =
      (G.neighborFinset x).filter (fun y => G.degree y = 5) := by
    ext y
    simp [fives,and_comm]
  unfold other
  simp only [eq]
  have c := Finset.card_filter_add_card_filter_not (s := G.neighborFinset x)
    (fun y => G.degree y = 5)
  rw [G.card_neighborFinset_eq_degree] at c
  exact Nat.sub_eq_of_eq_add' c.symm

theorem two (x y z : V) (a : G.Adj x y) (b : G.Adj x z) (ne : y ≠ z)
    (hy : G.degree y ≠ 5) (hz : G.degree z ≠ 5) : 2 ≤ other G x := by
  classical
  rw [row]
  exact Finset.one_lt_card.mpr ⟨y,Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr a,hy⟩,
    z,Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr b,hz⟩,ne⟩

theorem one (x y : V) (a : G.Adj x y) (h : 7 ≤ G.degree y) : 1 ≤ contacts G x := by
  classical
  unfold contacts
  exact Finset.card_pos.mpr ⟨y,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,h⟩,a.symm⟩⟩

theorem account (euler : (fives G).card = 12 + negativeCurvature G)
    (need : ∀ x ∈ fives G, 1 ≤ contacts G x)
    (reserve : ∀ y ∈ high G, 2 ≤ other G y) :
    12 + (∑ x ∈ fives G, (contacts G x - 1)) + (∑ y ∈ high G, (other G y - 2)) =
      4 * highCount G := by
  classical
  have links : (∑ x ∈ fives G, contacts G x) =
      ∑ y ∈ high G, ((fives G).filter (fun x => G.Adj y x)).card := by
    simp only [contacts,Finset.card_filter]
    rw [Finset.sum_comm]
  have slots (y) (hy : y ∈ high G) :
      ((fives G).filter (fun x => G.Adj y x)).card + (other G y - 2) =
        (G.degree y - 6) + 4 := by
    have d : 7 ≤ G.degree y := (Finset.mem_filter.mp hy).2
    have lo := reserve y hy
    unfold other at lo ⊢
    omega
  have sum := Finset.sum_congr (s₁ := high G) rfl slots
  rw [Finset.sum_add_distrib,← links,Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul] at sum
  have low := Finset.sum_congr (s₁ := fives G) rfl
    (fun x hx => Nat.sub_add_cancel (need x hx))
  rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,mul_one,euler] at low
  unfold highCount
  rw [← low, Nat.mul_comm (high G).card] at sum
  change _ + (12 + negativeCurvature G) + _ = negativeCurvature G + _ at sum
  apply Nat.add_left_cancel (n := negativeCurvature G)
  rw [← sum]
  ac_rfl

end Budget
end
end FourColor.Augment.Local.Port.Wheel
