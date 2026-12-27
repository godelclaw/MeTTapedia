import MettapediaFourColor.LocalPortFloodLoss

/-!
# Adding one more anchor after the first exterior colouring
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Flood
open FourColor.Augment.Local.Port.Dual RimWord FourColor.Augment.Local.Port.Dual.PlanarCuts
attribute [local instance] Classical.propDecidable
variable {W : Type} {H J : SimpleGraph W} {p q : W → Ink}

variable {S : Set W} {U Y : Finset W} {a : W}
variable {S' : Set W}

/-- The old field need only agree away from the new anchor.
All changes after its insertion preserve the enlarged support. -/
theorem add_anchor (pl : Disks H) (link : Linked H S) (apart : Apart H S Y)
    (old : Holds H S' Y p) (inside : ∀ i ∈ S, i ≠ a → i ∈ S') (member : a ∈ S)
    (safe : ∀ U ⊆ Y, (∀ j ∈ U, j ∉ S → ¬ Exits H S U j) → ¬OpenAt H S U a) :
    ∃ q, Holds H S Y q := by
  classical
  have name : ∃ c, ∀ i ∈ S', p i = c := by
    by_cases h : S'.Nonempty
    · obtain ⟨i,m⟩ := h
      exact ⟨p i,fun _ n => old.2 n m⟩
    exact ⟨0,fun j n => (h ⟨j,n⟩).elim⟩
  obtain ⟨c,s⟩ := name
  let q := fun i => if i = a then c else p i
  have fixed (i) (m : i ∈ S) : q i = c := by
    by_cases h : i = a
    · exact ite_eq_left h
    exact (ite_eq_right h).trans (s i (inside i m h))
  have ok : Holds H S (Y.erase a) q := by
    refine ⟨?_,fun i j m n => (fixed i m).trans (fixed j n).symm⟩
    intro i j e m n
    obtain ⟨u,v⟩ := Finset.mem_erase.mp m
    obtain ⟨w,t⟩ := Finset.mem_erase.mp n
    simpa only [q,ite_eq_right u,ite_eq_right w] using old.1 e v t
  apply promote pl link ok
  intro i m n U sub hard j t e
  have eq : i = a := Classical.byContradiction fun h => n (Finset.mem_erase.mpr ⟨h,m⟩)
  subst i
  exact safe U sub hard ⟨j,e,t,fun w => apart ⟨m,member⟩ ⟨sub t,w⟩ e⟩

end Flood

end
end FourColor.Augment.Local.Port.Height
