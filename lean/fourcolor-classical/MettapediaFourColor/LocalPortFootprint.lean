import MettapediaFourColor.LocalPortFanBudget

/-!
# Overlap of the high closed stars

Count every incidence with a high vertex, including its centre.
Give one incidence to each vertex. The excess counts the high
neighbours at a high vertex and all but one at every low vertex.
The total excess plus the number of sixes is exactly 6h − 12.
-/
namespace FourColor.Augment.Local.Port.Wheel.Budget
open SimpleGraph CurvatureSixStarSupply
noncomputable section
variable {V : Type} [Fintype V] (G : SimpleGraph V) [G.LocallyFinite]

def sixes : Finset V := Finset.univ.filter fun v => G.degree v = 6

def copies (v : V) : ℕ := contacts G v + if 7 ≤ G.degree v then 1 else 0

def overlap : ℕ := ∑ v, (copies G v - 1)

theorem footprint (cover : ∀ v, 1 ≤ copies G v) :
    Fintype.card V + overlap G = negativeCurvature G + 7 * highCount G := by
  classical
  have edges : (∑ x, contacts G x) = ∑ y ∈ high G, G.degree y := by
    simp only [contacts,Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro y _
    have eq : Finset.univ.filter (fun x => G.Adj y x) = G.neighborFinset y := by
      ext z
      simp
    rw [← Finset.card_filter,eq,G.card_neighborFinset_eq_degree]
  have centers : (∑ x, if 7 ≤ G.degree x then 1 else 0 : ℕ) = highCount G := by
    rw [← Finset.card_filter]
    rfl
  have slots : (∑ y ∈ high G, G.degree y) = negativeCurvature G + 6 * highCount G := by
    have e := Finset.sum_congr (s₁ := high G) rfl (fun y hy =>
      Nat.sub_add_cancel (show 6 ≤ G.degree y from Nat.le_of_lt (Finset.mem_filter.mp hy).2))
    rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,Nat.mul_comm _ 6] at e
    exact e.symm
  have total := Finset.sum_congr (s₁ := Finset.univ) rfl (fun x _ => Nat.sub_add_cancel (cover x))
  rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,mul_one,Finset.card_univ] at total
  change overlap G + Fintype.card V = ∑ x, copies G x at total
  simp only [copies,Finset.sum_add_distrib,edges,centers,slots] at total
  omega

theorem classes (minimum : ∀ v, 5 ≤ G.degree v) :
    Fintype.card V = (fives G).card + highCount G + (sixes G).card := by
  classical
  have eq : Finset.univ = (fives G ∪ high G) ∪ sixes G := by
    ext x
    simp only [Finset.mem_union,high,fives,sixes,Finset.mem_filter,Finset.mem_univ,
      true_and,true_iff]
    have := minimum x
    omega
  have dis : Disjoint (fives G ∪ high G) (sixes G) := by
    apply Finset.disjoint_left.mpr
    intro x
    simp only [Finset.mem_union,high,fives,sixes,Finset.mem_filter,Finset.mem_univ,true_and]
    omega
  rw [← Finset.card_univ,eq,Finset.card_union_of_disjoint dis,
    Finset.card_union_of_disjoint (fives_high_disjoint G)]
  rfl

theorem balance (minimum : ∀ v, 5 ≤ G.degree v)
    (euler : (fives G).card = 12 + negativeCurvature G) (cover : ∀ v, 1 ≤ copies G v) :
    12 + (sixes G).card + overlap G = 6 * highCount G := by
  have total := footprint G cover
  rw [classes G minimum,euler] at total
  omega

end
end FourColor.Augment.Local.Port.Wheel.Budget
