import Mettapedia.Combinatorics.WitnessRigidity.PatternRateRepeat
import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderFraction

/-!
# Grouping coordinates before covering or packing
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
open Finset CrossRead AnchorGraph
open scoped Classical

noncomputable section

open scoped BigOperators

open Filter Topology SpokeFit PatternRate

variable {X Y K : Type*} {R : X → X → Prop} {c : X → X → ℝ} {a b n m : ℕ}


variable {k : ℕ}

theorem bill_flatten (c : X → X → ℝ) (x y : Fin n → Fin k → X) :
    bill c (flatten X n k x) (flatten X n k y) = bill (bill c) x y := by
  rw [bill,← finProdFinEquiv.sum_comp,Fintype.sum_prod_type]
  simp [bill,flatten]

theorem danger_flatten {x y : Fin n → Fin k → X} :
    Dangerous R c (Fin (n*k)) (flatten X n k x) (flatten X n k y) ↔
      Dangerous (Power (Fin k) R) (bill c) (Fin n) x y := by
  rw [Dangerous,Dangerous,bill_flatten]
  exact and_congr (PatternRate.flatten_test (R := R)) Iff.rfl

theorem relabel [Fintype X] [Fintype Y] (e : X ≃ Y) {T : Y → Y → Prop}
    (h : ∀ x y, R x y ↔ T (e x) (e y)) : number R = number T := by
  obtain ⟨f,hf⟩ := realize R
  obtain ⟨g,hg⟩ := realize T
  have ha : Proper R (g ∘ e) := fun x y hr he =>
    e.injective (hg _ _ ((h _ _).mp hr) he)
  have hb : Proper T (f ∘ e.symm) := fun x y ht he =>
    e.symm.injective (hf _ _ ((h _ _).mpr (by simpa using ht)) he)
  exact le_antisymm (by simpa using upper ha) (by simpa using upper hb)

variable [Fintype X]

theorem grouped_cost {T : Y → Y → Prop} {p : Y → Y → ℝ} [Fintype Y]
    (e : Y ≃ (Fin k → X))
    (ht : ∀ x y, T x y ↔ Power (Fin k) R (e x) (e y))
    (hp : ∀ x y, p x y = bill c (e x) (e y)) (n : ℕ) : cost T p n = cost R c (n*k) := by
  apply relabel ((Equiv.arrowCongr (Equiv.refl _) e).trans (flatten X n k))
  intro x y
  rw [Equiv.trans_apply,Equiv.trans_apply,danger_flatten]
  exact and_congr (forall_congr' fun i => ht _ _) (by
    simp only [bill,hp,Equiv.arrowCongr_apply,Equiv.refl_symm,Function.comp_apply,Equiv.refl_apply])

theorem Cover.grouped [Fintype Y] [Nonempty Y] [Fintype K] [Nonempty K]
    {T : Y → Y → Prop} {p : Y → Y → ℝ} {S : Y → Finset K} {u : K → Y → ℝ}
    (h : Cover T p a S u) (ha : 0 < a) (hc : Normal c) (e : Y ≃ (Fin k → X))
    (ht : ∀ x y, T x y ↔ Power (Fin k) R (e x) (e y))
    (hp : ∀ x y, p x y = bill c (e x) (e y))
    {r : ℝ} (hr : Rate (cost R c) r) : (a : ℝ) * r^k ≤ Fintype.card K := by
  have hz : Normal p := fun x => (hp x x).trans (hc.diagonal _)
  obtain ⟨s,hs⟩ := AnchorOrder.rate T hz
  have hl : r^k ≤ s := by
    refine root_lower hs.2.2 (pow_nonneg (zero_le_one.trans hr.1) _) ?_
    intro n _
    rw [← pow_mul,Nat.mul_comm,grouped_cost e ht hp]
    exact hr.2.1 _
  exact (mul_le_mul_of_nonneg_left hl (by positivity)).trans (h.rate hz ha hs)
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
