import Mettapedia.Combinatorics.WitnessRigidity.SwitchFaceLocal

/-!
# One NOT on every fixed chain, and the sharp global cost
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SwitchFace
open Finset InversionBatches SharedNot
open scoped Classical

variable {X W L M R J : Type*}

noncomputable section

variable [Fintype L] [Fintype M] [Nonempty L] [Nonempty M]
    {S : Finset L} {U : Finset M} {x y : Finset (L × M)} {t : M} {i : L} {n : ℕ}
variable [Fintype J] {e : L ⊕ M → J → Bool}

omit [Nonempty M] in
theorem ends : EndsCover (active (L := L) (M := M)) := by
  intro x
  obtain ⟨w,hw⟩ := some_active x
  refine ⟨w,hw,?_⟩
  cases w
  · exact Or.inl (active_left _)
  · exact Or.inr (active_right _)

def signals {Z : Type*} (f : Z → Finset (L × M)) :=
  columns fun z i => decide (i ∈ f z)

omit [Nonempty L] [Nonempty M] in
theorem restricted {Z : Type*} [LinearOrder Z] {f : Z → Finset (L × M)}
    (hf : StrictMono f) : OrderReads (signals f) := by
  unfold OrderReads signals
  rw [seen_columns]
  funext x y
  apply propext
  rw [← hf.le_iff_le]
  exact ⟨fun h i hi => of_decide_eq_true (Bool.le_iff_imp.mp (h i) (decide_eq_true hi)),
    fun h i => Bool.le_iff_imp.mpr fun hi => decide_eq_true (h (of_decide_eq_true hi))⟩

theorem gap (he : Code e) :
    Verifies wires e active 1 ∧
    (∀ (Z : Type) [Fintype Z] [LinearOrder Z] (f : Z → Finset (L × M)), StrictMono f →
      Selects (signals f) e (fun z w => active (f z) w) 1) ∧
    (∀ k, Selects wires e active k ↔ Fintype.card L + Fintype.card M ≤ 2^k) := by
  refine ⟨(axis_circuit (n := 0) he).1,?_,fun k => (axis_circuit (n := k) he).2⟩
  intro Z _ _ f hf
  exact (select_iff (restricted hf) he).mpr (ends.chain active_convex hf.monotone)

theorem one_column (he : Code e) (h : Fintype.card M = 1) :
    (∀ k, Selects wires e active k ↔ Fintype.card (L × M) < 2^k) := by
  intro k
  rw [(gap he).2.2 k,Fintype.card_prod,h,mul_one]
  rfl

end

end Mettapedia.Combinatorics.WitnessRigidity.SwitchFace
