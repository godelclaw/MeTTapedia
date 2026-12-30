import Mettapedia.Combinatorics.WitnessRigidity.FiberMonitorCompatible

/-!
# Infeasible partial totals share a single false residual
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FiberMonitor
open Finset CrossRead SkipProgram ResidualMemory
open scoped Classical

noncomputable section


variable {I Q A : Type} [Fintype I] {G : I → I → Prop} {side : I → Bool}
variable {M : Machine I Q} {q l b r : ℕ} {f g : Test I}

variable {B : Type} {v : I → B} {U V : Finset I} {x y : Bits I} {i : I} {a : B}

variable [AddCancelCommMonoid B]

theorem dead (v : I → B) (a : B) (U : Finset I) :
    (fun _ => False) ∈ menu (cell v a) U ↔ feasible v a U ≠ forms v Uᶜ := by
  rw [mem_menu]
  constructor
  · rintro ⟨x,hx⟩ he
    have hh : tally v Uᶜ x ∈ feasible v a U := by
      rw [he]; exact mem_forms.mpr ⟨x,rfl⟩
    obtain ⟨y,hy⟩ := (mem_feasible.mp hh).2
    rw [cell,section_test] at hx
    exact (congrFun hx y).mp hy
  intro he
  have hh : ¬ forms v Uᶜ ⊆ feasible v a U :=
    fun h => he (Subset.antisymm (filter_subset _ _) h)
  obtain ⟨b,hb,hf⟩ := not_subset.mp hh
  obtain ⟨x,rfl⟩ := mem_forms.mp hb
  refine ⟨x,?_⟩
  rw [cell,section_test]
  exact funext fun y => propext
    ⟨fun h => hf (mem_feasible.mpr ⟨hb,y,h⟩),False.elim⟩

theorem exact_card (v : I → B) (a : B) (U : Finset I) :
    (menu (cell v a) U).card = (feasible v a U).card +
      if feasible v a U = forms v Uᶜ then 0 else 1 := by
  rw [← count,← card_filter_add_card_filter_not (s := menu (cell v a) U) (fun f => ∃ y, f y)]
  congr 1
  have he (f : Test I) : (¬ ∃ y, f y) ↔ f = fun _ => False := by
    constructor
    · exact fun h => funext fun y => propext ⟨fun hy => h ⟨y,hy⟩,False.elim⟩
    rintro rfl
    simp
  simp only [he,filter_eq',dead]
  split <;> simp_all
end

end Mettapedia.Combinatorics.WitnessRigidity.FiberMonitor
