import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.SetTheory.Cardinal.Finite

/-! # Partition a finite witness set by its actual observation

The observation list is duplicate-free and covers the witnesses. The
sum counts its fibres; no observation is required to be independently
realizable.
-/
namespace Mettapedia.GraphTheory.FourColor.Compositional.FiniteObservationCount

set_option autoImplicit false
noncomputable section

theorem partition {A B : Type*} [Finite A] (observe : A → B) (values : List B)
    (nodup : values.Nodup) (covers : ∀ a, observe a ∈ values) :
    Nat.card A = (values.map (fun b => Nat.card {a : A // observe a = b})).sum := by
  classical
  letI : Fintype A := Fintype.ofFinite A
  rw [← List.sum_toFinset _ nodup]
  simp only [Nat.card_eq_fintype_card,Fintype.card_subtype]
  exact Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := values.toFinset)
    (fun a _ => List.mem_toFinset.mpr (covers a))

end
end Mettapedia.GraphTheory.FourColor.Compositional.FiniteObservationCount
