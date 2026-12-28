import MettapediaFourColor.StraightPoleCentreColumn

/-!
# A fractional cover needs a genuine centre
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
variable {I : Type} {n : ℕ} (s : I → Finset W) (rows : I → Option W) (T : Finset I)

def represents (G : SimpleGraph W) (s : Finset W) (r : Option W) :=
  match r with
  | none => s.card ≤ 4
  | some a => ∀ x ∈ s, a = x ∨ G.Adj a x

omit [Fintype W] [G.LocallyFinite] in
theorem label_row {A : Finset W} (h : Region G A) : ∃ r, represents G A r := by
  rcases h with few|⟨a,seen⟩
  · exact ⟨none,few⟩
  exact ⟨some a,seen⟩

omit [Fintype W] [G.LocallyFinite] in
theorem expand_row {A : Finset W} {r : Option W} (h : represents G A r)
    (m : x ∈ A) : meets G A r x := by
  cases r
  · exact m
  exact h x m

theorem has_centre (pos : 0 < n) (count : T.card ≤ 2 * n)
    (many : 9 ≤ (LargeFaces G).card) (rep : ∀ i, represents G (s i) (rows i))
    (all : ∀ y ∈ LargeFaces G, n ≤ (T.filter fun i => meets G (s i) (rows i) y).card) :
    ∃ i ∈ T, ∃ a : W, rows i = some a := by
  by_contra! empty
  let f (i : I) (x : W) : ℕ := if meets G (s i) (rows i) x then 1 else 0
  have lower (x : W) (m : x ∈ LargeFaces G) : n ≤ ∑ i ∈ T, f i x := by
    simpa only [f, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one] using
      (show n ≤ ∑ _i ∈ T.filter (fun i => meets G (s i) (rows i) x), (1 : ℕ) by
        simpa using all x m)
  have upper (i : I) (m : i ∈ T) : (∑ x ∈ LargeFaces G, f i x) ≤ 4 := by
    have e : rows i = none := by
      cases hi : rows i
      · rfl
      exact False.elim (empty i m _ hi)
    have small : (s i).card ≤ 4 := by simpa [e,represents] using rep i
    simp only [f,e,meets,← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
    exact (Finset.card_le_card (fun x mx => (Finset.mem_filter.mp mx).2)).trans small
  have lo := Finset.sum_le_sum lower
  have hi := Finset.sum_le_sum upper
  rw [Finset.sum_comm] at lo
  have cost := lo.trans hi
  simp only [Finset.sum_const,smul_eq_mul] at cost
  have := (Nat.mul_le_mul_right n many).trans cost
  omega

include geo in
theorem debit_bound (h : Guards R) (noTurn : ¬SoleTurn G) {A : Finset W}
    {r : Option W} (rep : represents G A r) :
    (∑ x, debit G A r x) ≤ 300 := by
  cases r with
  | some a => exact (account_limit geo h noTurn a).1
  | none =>
    have small : A.card ≤ 4 := rep
    have cap := Finset.sum_le_sum (s := A) fun x _ => any_price geo h noTurn x
    rw [Finset.sum_const,nsmul_eq_mul] at cap
    simp only [debit,← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
    omega

end Centre

end
end FourColor.Augment.Local.Straight.Surround
