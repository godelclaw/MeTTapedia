import MettapediaFourColor.LocalPortFloodImprove

/-!
# Making one more vertex of the equality support live
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Flood
open FourColor.Augment.Local.Port.Dual RimWord FourColor.Augment.Local.Port.Dual.PlanarCuts
attribute [local instance] Classical.propDecidable
variable {W : Type} {H J : SimpleGraph W} {p q : W → Ink}

variable {S : Set W} {Y Z : Finset W} {v a b x : W}

/-- The new live vertex already has the common name. Reopen just enough
of the exterior to separate it from every surviving neighbour. -/
theorem promote (pl : Disks H) (link : Linked H S) (old : Holds H S Y p)
    (step : ∀ i ∈ Z, i ∉ Y → ∀ U ⊆ Z,
      (∀ j ∈ U, j ∉ S → ¬ Exits H S U j) → ∀ j ∈ U, ¬ H.Adj i j) :
    ∃ q, Holds H S Z q := by
  classical
  suffices claim : ∀ U ⊆ Z, ∃ q, Holds H S U q from claim Z (Finset.Subset.refl _)
  intro U
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    intro sub
    by_cases h : ∃ j ∈ U, j ∉ S ∧ Exits H S U j
    · obtain ⟨j,m,e,f⟩ := h
      obtain ⟨q,r⟩ := ih _ (Finset.erase_ssubset m) ((Finset.erase_subset j U).trans sub)
      exact restore pl link e f r
    have stuck := fun i m s t => h ⟨i,m,s,t⟩
    refine ⟨p,?_,old.2⟩
    intro i j e a b
    exact old.1 e (Classical.byContradiction fun t => step i (sub a) t U sub stuck j b e)
      (Classical.byContradiction fun t => step j (sub b) t U sub stuck i a e.symm)

end Flood

end
end FourColor.Augment.Local.Port.Height
