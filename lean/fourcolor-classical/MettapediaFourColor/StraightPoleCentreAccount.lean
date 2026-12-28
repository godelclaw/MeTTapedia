import MettapediaFourColor.StraightPoleCentreMargin

/-!
# The signed cost of a closed neighbourhood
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

variable {c u : W}


open Port.Wheel Parallel Ternary

namespace Centre
def worth (G : SimpleGraph W) [G.LocallyFinite] (x : W) : ℤ :=
  if 7 ≤ G.degree x then 300 - valueAt G x else 0

def account (G : SimpleGraph W) [G.LocallyFinite] (a x : W) : ℤ :=
  (if a = x then worth G x else 0) + (if G.Adj a x then bill G x else 0)

omit [Fintype W] in
theorem nonneg_bill (x : W) : 0 ≤ bill G x := by
  unfold bill
  split_ifs <;> omega

omit [Fintype W] in
theorem worth_le (x : W) : worth G x ≤ bill G x := by
  unfold worth bill shortfall
  split_ifs <;> omega

omit [Fintype W] in
theorem off_account (ne : a ≠ x) : 0 ≤ account G a x := by
  have := nonneg_bill (G := G) x
  simp only [account,ne,↓reduceIte,zero_add]
  split_ifs <;> omega

omit [Fintype W] in
theorem covered (hit : a = x ∨ G.Adj a x) : worth G x ≤ account G a x := by
  have := nonneg_bill (G := G) x
  have := worth_le (G := G) x
  rcases hit with rfl|e
  · simp [account]
  simp only [account,e,↓reduceIte]
  split_ifs <;> omega

theorem account_total (a : W) : ∑ x, account G a x = worth G a + neighbourBill G a := by
  have eq : Finset.univ.filter (G.Adj a) = G.neighborFinset a := by ext; simp
  unfold account neighbourBill
  rw [Finset.sum_add_distrib,← Finset.sum_filter (p := G.Adj a),eq]
  simp

theorem worth_total :
    ∑ x, worth G x = 300 * ((LargeFaces G).card : ℤ) - ∑ a ∈ LargeFaces G, valueAt G a := by
  unfold worth
  rw [← Finset.sum_filter,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
  exact congrArg (· - ∑ a ∈ LargeFaces G, valueAt G a) (mul_comm _ _)

variable (h : Guards R) (noTurn : ¬SoleTurn G)
include geo h noTurn

theorem account_limit (a : W) :
    (∑ x, account G a x) ≤ 300 ∧ (300 ≤ (∑ x, account G a x) → Spill G) := by
  rw [account_total,worth]
  split
  · next high =>
      have le : neighbourBill G a ≤ valueAt G a := pay geo h noTurn high
      refine ⟨by omega,fun big => ?_⟩
      by_contra clean
      have := margin geo h noTurn clean high
      omega
  next low =>
    obtain ⟨le,tight⟩ := low_total geo h noTurn (a := a) (by omega)
    rw [zero_add]
    refine ⟨le,fun big => ?_⟩
    obtain ⟨five,many⟩ := tight big
    exact ⟨a,five,by omega⟩

theorem outside_cost (a : W) : (∑ x, account G a x) + 300 < ∑ x, worth G x := by
  obtain ⟨le,tight⟩ := account_limit geo h noTurn a
  rw [worth_total]
  have := weighted_ceiling geo h
  by_cases eq : 300 ≤ ∑ x, account G a x
  · have := strict_budget geo h (tight eq)
    omega
  omega


end Centre

end
end FourColor.Augment.Local.Straight.Surround
