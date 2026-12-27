import Mettapedia.Combinatorics.WitnessRigidity.PatternRateOrders
import Mettapedia.Combinatorics.WitnessRigidity.PricedControls

/-!
# Sharp cost of a continuation that selects the order
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PatternRate
open Finset Priced SpokeFit
open scoped Classical

variable {W I : Type*} [Fintype W] [Fintype I] [Nonempty I]

/-- Only the first coordinate affects compatibility. -/
def visible (a b : W × I) := a.1 = b.1

noncomputable def price (i : I) (a : W × I) : ℕ := if a.2 = i then 0 else 1

theorem visible_ordered : ordered (visible (W := W) (I := I)) = Fintype.card W := by
  apply le_antisymm
  · obtain ⟨w,x,p⟩ := ordered_pattern (visible (W := W) (I := I))
    have inj : Function.Injective (Prod.fst ∘ w) := by
      intro i j e
      change (w i).1 = (w j).1 at e
      rcases le_total i j with le | le
      · exact p.2.2.2 i j le (e.trans (p.2.2.1 j))
      · exact (p.2.2.2 j i le (e.symm.trans (p.2.2.1 i))).symm
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ inj
  let f (i : Fin (Fintype.card W)) := ((Fintype.equivFin W).symm i,Classical.arbitrary I)
  have get {i j} (e : visible (f i) (f j)) : i = j := (Fintype.equivFin W).symm.injective e
  exact ordered_bound ⟨f,f,fun _ _ h => get (congrArg Prod.fst h),
    fun _ => mem_univ _,fun _ => rfl,fun _ _ _ e => get e⟩

omit [Nonempty I] in
theorem switch_count :
    width (visible (W := W) (I := I)) (fun w x => price x.2 w) univ =
      Fintype.card W * Fintype.card I := by
  rw [← Fintype.card_prod,← card_univ]
  apply Priced.maximal_iff.mpr
  intro w _
  refine ⟨w,rfl,fun v _ e pay => Prod.ext e ?_⟩
  by_contra ne
  simp [price,ne] at pay

theorem sharp :
    width (visible (W := W) (I := I)) (fun w x => price x.2 w) univ =
      Fintype.card I * ordered (visible (W := W) (I := I)) := by
  rw [switch_count,visible_ordered,mul_comm]

/-- Every length retains just one static distinction on universal support.
Comparing two prices at a continuation can recover all words. -/
theorem full (W : Type*) [Fintype W] [Nonempty W] (n : ℕ) :
    let R := fun (_ _ : W) => True
    priced R n = 1 ∧
    width (repeatTest R n) (fun u x => if u = x then 0 else (1 : ℕ)) univ =
      Fintype.card W ^ n := by
  intro R
  have eq : repeatTest R n = (fun _ _ => True) := by ext; simp [repeatTest,R]
  refine ⟨le_antisymm ?_ ((free_pos (w := Classical.arbitrary W)
    (x := Classical.arbitrary W) (R := R) trivial n).trans_le (free_le_priced R n)),?_⟩
  · unfold priced
    rw [eq]
    obtain ⟨p,h⟩ := triangular_iff.mp (ordered_pattern
      (fun (_ _ : Fin n → W) => True))
    exact h.trans (all_ones_ordered p)
  · rw [eq,all_ones_context]
    simp

end Mettapedia.Combinatorics.WitnessRigidity.PatternRate
