import MettapediaFourColor.LocalPortFloodAccess

/-!
# Retaining an exterior colouring while the support is isolated
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Flood
open FourColor.Augment.Local.Port.Dual RimWord FourColor.Augment.Local.Port.Dual.PlanarCuts
attribute [local instance] Classical.propDecidable
variable {W : Type} {H J : SimpleGraph W} {p q : W → Ink}

variable {S : Set W} {U Y : Finset W}

def FieldOn (H : SimpleGraph W) (U : Finset W) :=
  ∃ p : W → Ink, ∀ ⦃i j⦄, H.Adj i j → i ∈ U → j ∈ U → p i ≠ p j

/-- Kept vertices outside the support retain their actual colours. -/
theorem FieldOn.isolate (field : FieldOn H Y) (sub : U ⊆ Y)
    (apart : Apart H S U) (shut : ¬∃ x, AtRisk H S U x) :
    ∃ p, Holds H S U p := by
  obtain ⟨p,h⟩ := field
  refine ⟨fun i => if i ∈ S then 0 else p i,?_,?_⟩
  · intro i j e a b
    by_cases u : i ∈ S
    · exact (shut ⟨i,⟨a,u⟩,j,e,b,fun t => apart ⟨a,u⟩ ⟨b,t⟩ e⟩).elim
    by_cases v : j ∈ S
    · exact (shut ⟨j,⟨b,v⟩,i,e.symm,a,u⟩).elim
    simpa only [ite_eq_right u,ite_eq_right v] using h e (sub a) (sub b)
  intro i j u v
  simp only [ite_eq_left u,ite_eq_left v]

theorem retained (pl : Disks H) (link : Linked H S)
    (no : ¬∃ p, Holds H S Y p) :
    ∃ U ⊆ Y, Stalled H S U ∧ ¬∃ p, Holds H S U p := by
  classical
  induction Y using Finset.strongInductionOn with
  | _ Y ih =>
    by_cases h : ∃ i ∈ Y, i ∉ S ∧ Exits H S Y i
    · obtain ⟨i,m,e,t⟩ := h
      obtain ⟨U,u,hard,w⟩ := ih _ (Finset.erase_ssubset m) (by
        rintro ⟨p,hp⟩
        exact no (restore pl link e t hp))
      exact ⟨U,u.trans (Finset.erase_subset _ _),hard,w⟩
    exact ⟨Y,Finset.Subset.refl _,fun i m off t => h ⟨i,m,off,t⟩,no⟩

end Flood

end
end FourColor.Augment.Local.Port.Height
