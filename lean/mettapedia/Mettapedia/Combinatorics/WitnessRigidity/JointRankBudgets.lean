import Mettapedia.Combinatorics.WitnessRigidity.JointRankAvailability

/-!
# Sharp bounds with arbitrary finite partially ordered price levels
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.JointRank
open Matrix Finset
open scoped Classical

variable {I P X Y K : Type*} [Field K] [Fintype I] [DecidableEq I] [Fintype X] [Fintype Y]
  {F : Finset (Finset I)}

omit [Fintype I] [DecidableEq I] in
theorem comparison (K P : Type*) [Field K] [Fintype P] [PartialOrder P] :
    (table K (fun a b : P => a ≤ b)).rank = Fintype.card P := by
  apply rank_of_det_ne_zero
  suffices (table K (fun a b : P => a ≤ b)).det = 1 from this.trans_ne one_ne_zero
  apply SwitchCut.det_by_price _ (fun x => (univ.filter fun z => x ≤ z).card)
  · intro x
    simp [table]
  intro x y nz ne
  have le : x ≤ y := by simpa [table] using nz
  apply card_lt_card
  constructor
  · intro i hi
    exact mem_filter.mpr ⟨mem_univ _,le.trans (mem_filter.mp hi).2⟩
  intro back
  exact ne (le.antisymm (mem_filter.mp (back (show x ∈ univ.filter (fun z => x ≤ z) by simp))).2)

variable (Q : I → Type*) [∀ i, Fintype (Q i)] [∀ i, PartialOrder (Q i)]

def price (i : I) (a b : Q i) := a ≤ b

omit [Fintype I] [DecidableEq I] in
theorem price_rank (K : Type*) [Field K] (i : I) :
    (table K (price Q i)).rank = Fintype.card (Q i) :=
  comparison K (Q i)

theorem budget (K : Type*) [Field K] (E : I → X → Prop) (D : I → Y → Prop)
    (u : ∀ i, X → Q i) (v : ∀ i, Y → Q i) (h : Covers F (usingState E D (price Q) u v)) :
    (table K (accepts (usingState E D (price Q) u v))).rank ≤
      weight F (fun i => Fintype.card (Q i)) := by
  simpa only [price_rank] using shared E D K (price Q) u v h

theorem budget_sharp (K : Type*) [Field K] [∀ i, Nonempty (Q i)] (down : Downward F) :
    Covers F (enabled (price Q) F) ∧
    (table K (accepts (enabled (price Q) F))).rank = weight F (fun i => Fintype.card (Q i)) := by
  refine ⟨legal _ down,?_⟩
  simpa only [price_rank] using sharp (price Q) K down

end Mettapedia.Combinatorics.WitnessRigidity.JointRank
