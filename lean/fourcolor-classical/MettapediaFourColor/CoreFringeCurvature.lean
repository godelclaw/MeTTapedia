import MettapediaFourColor.SphericalSixStarSupply

/-!
# Euler curvature supplies a low-degree fringe around an actual core

The core vertex can have arbitrary degree. If every remote vertex has
degree at least five, a fringe with no low-degree vertex needs at least
six remote fives, and one more for each fringe vertex of degree at least
six. This is a uniform geometric count, with no colouring hypothesis.
-/
namespace FourColor.CoreFringeCurvature

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation

noncomputable section
attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj] [G.LocallyFinite] (core : V)

def remoteFive : Finset V :=
  Finset.univ.filter (fun v => v ≠ core ∧ ¬ G.Adj core v ∧ G.degree v = 5)

def highFringe : Finset V :=
  Finset.univ.filter (fun v => G.Adj core v ∧ 6 ≤ G.degree v)

theorem remote_budget
    (balance : (∑ v : V, (6 - (G.degree v : ℤ))) = 12)
    (remote : ∀ v, v ≠ core → ¬ G.Adj core v → 5 ≤ G.degree v)
    (fringe : ∀ v, G.Adj core v → 5 ≤ G.degree v) :
    6 + (highFringe G core).card ≤ (remoteFive G core).card := by
  have terms (v : V) : (6 - (G.degree v : ℤ)) ≤
      (if v = core then 6 - (G.degree core : ℤ) else 0) +
        (if G.Adj core v then (1 : ℤ) else 0) +
        (if v ∈ remoteFive G core then (1 : ℤ) else 0) -
        (if v ∈ highFringe G core then (1 : ℤ) else 0) := by
    by_cases atCore : v = core
    · subst v
      simp [remoteFive,highFringe]
    · by_cases near : G.Adj core v
      · have low := fringe v near
        by_cases high : 6 ≤ G.degree v
        · have bound : 6 - (G.degree v : ℤ) ≤ 0 := by omega
          simpa [remoteFive,highFringe,atCore,near,high] using bound
        · have five : G.degree v = 5 := by omega
          simp [remoteFive,highFringe,atCore,near,five]
      · have low := remote v atCore near
        by_cases five : G.degree v = 5
        · simp [remoteFive,highFringe,atCore,near,five]
        · have bound : 6 - (G.degree v : ℤ) ≤ 0 := by omega
          simpa [remoteFive,highFringe,atCore,near,five] using bound
  have bound := Finset.sum_le_sum (s := Finset.univ) (fun v _ => terms v)
  have centre : (∑ v : V, if v = core then 6 - (G.degree core : ℤ) else 0) =
      6 - (G.degree core : ℤ) := by simp
  have neighbourSet : Finset.univ.filter (G.Adj core) = G.neighborFinset core := by
    ext v
    simp
  have neighbours : (∑ v : V, if G.Adj core v then (1 : ℤ) else 0) =
      (G.degree core : ℤ) := by
    rw [Finset.sum_boole,neighbourSet,G.card_neighborFinset_eq_degree]
  have far : (∑ v : V, if v ∈ remoteFive G core then (1 : ℤ) else 0) =
      ((remoteFive G core).card : ℤ) := by simp
  have high : (∑ v : V, if v ∈ highFringe G core then (1 : ℤ) else 0) =
      ((highFringe G core).card : ℤ) := by simp
  rw [balance] at bound
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib] at bound
  rw [centre,neighbours,far,high] at bound
  have result : (6 : ℤ) + (highFringe G core).card ≤ (remoteFive G core).card := by omega
  exact_mod_cast result

theorem supplied_low
    (balance : (∑ v : V, (6 - (G.degree v : ℤ))) = 12)
    (remote : ∀ v, v ≠ core → ¬ G.Adj core v → 5 ≤ G.degree v)
    (few : (remoteFive G core).card ≤ 5) :
    ∃ v, G.Adj core v ∧ G.degree v ≤ 4 := by
  by_contra none
  have fringe : ∀ v, G.Adj core v → 5 ≤ G.degree v := by
    intro v adjacent
    by_contra low
    exact none ⟨v,adjacent,by omega⟩
  have bound := remote_budget G core balance remote fringe
  omega

theorem sharp_six
    (balance : (∑ v : V, (6 - (G.degree v : ℤ))) = 12)
    (remote : ∀ v, v ≠ core → ¬ G.Adj core v → 5 ≤ G.degree v)
    (few : (remoteFive G core).card ≤ 6)
    (fringe : ∀ v, G.Adj core v → 5 ≤ G.degree v) :
    ∀ v, G.Adj core v → G.degree v = 5 := by
  have bound := remote_budget G core balance remote fringe
  intro v adjacent
  have low := fringe v adjacent
  by_contra different
  have member : v ∈ highFringe G core := by simp [highFringe,adjacent,show 6 ≤ G.degree v by omega]
  have positive := Finset.card_pos.mpr ⟨v,member⟩
  omega

theorem spherical_supplier (rotation : Data G) (sphere : SphericalSixStarSupply.Sphere G rotation)
    (remote : ∀ v, v ≠ core → ¬ G.Adj core v → 5 ≤ G.degree v)
    (few : (remoteFive G core).card ≤ 5) :
    ∃ v, G.Adj core v ∧ G.degree v ≤ 4 :=
  supplied_low G core (SphericalSixStarSupply.curvature G rotation sphere) remote few

end
end FourColor.CoreFringeCurvature
