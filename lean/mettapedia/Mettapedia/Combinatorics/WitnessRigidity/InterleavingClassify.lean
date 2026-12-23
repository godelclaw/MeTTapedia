import Mettapedia.Combinatorics.WitnessRigidity.InterleavingPrincipal

/-!
# Exactly when all partner games give the same answer from the two summaries
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Interleaving
open Set
open scoped Classical
universe u v
variable {X : Type u} {Y : Type v}
variable {g : Tree X} {h : Tree Y} {R : X → Y → Prop}
variable {a : Profile X} {b : Profile Y} {p : X → Prop} {q : Y → Prop}
theorem determined (ha : a.Principal ∨ a.dual.Principal)
    (hc : Crosses a b R) : Serial a b R := by
  rcases ha with ha|ha
  · left
    apply a.mono _ (Profile.principal.mp ha)
    intro x hx
    simpa using hc.image hx
  right
  have hb := hc.image (Profile.principal.mp ha)
  apply b.mono _ hb
  rintro y ⟨x,hx,he⟩
  have hp : a (fun t => t = x) := by
    unfold Profile.unavoidable at hx
    rwa [Profile.involutive] at hx
  exact a.mono (fun t (ht : t = x) => show R t y by rw [ht]; exact he) hp

/-- It suffices to test equality against one's own dual. -/
theorem classify :
    (∀ (Y : Type u) (b : Profile Y) (R : X → Y → Prop), Crosses a b R → Serial a b R) ↔
      a.Principal ∨ a.dual.Principal := by
  refine ⟨fun h => ?_,fun ha _ _ _ => determined ha⟩
  exact Profile.serial_eq.mp (h X a.dual Eq Profile.mirror)

theorem timing (a : Profile X) :
    Joint Eq (late a) (late a.dual) ∧
    (Joint Eq (early a) (early a.dual) ↔ a.Principal ∨ a.dual.Principal) :=
  ⟨late_pair.mpr Profile.mirror,early_pair.trans Profile.serial_eq⟩

end Mettapedia.Combinatorics.WitnessRigidity.Interleaving
