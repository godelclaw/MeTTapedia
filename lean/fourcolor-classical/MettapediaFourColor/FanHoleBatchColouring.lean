import MettapediaFourColor.FanHoleBatchStep
import MettapediaFourColor.EulerianColouring
import MettapediaFourColor.IndependentThreeColourExtension

/-!
# Joint parity-controlled fan fillings

Fill an independently chosen set of five- or six-valent stars. The exact
joint parity equation is preserved at every step, including vertices shared
by several boundary rings. Native sphere preservation and strict descent
lead to one complete Eulerian three-colouring. One fourth colour restores
all removed centres, with no independent marginal choices.
-/

namespace FourColor.FanHoleBatch

open Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere FanHoleSite
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V E I : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (geometry : Geometry R) (sites : I → Site R)
  (independent : Independent R sites)

/-- The retained vertices are the same original vertices at every stage. -/
def retainedVertex (a : I) (v : ↥(Kept sites)) :
    ↥(Kept (remaining sites geometry independent a)) :=
  ⟨⟨v.val,v.property a⟩,(remaining_kept sites geometry independent a _).mpr v.property⟩

def pullback (a : I)
    (C : ((rotationPrimalGraph ((sites a).fill geometry)).induce
      (Kept (remaining sites geometry independent a))).Coloring (Fin 3)) :
    ((rotationPrimalGraph R).induce (Kept sites)).Coloring (Fin 3) := by
  refine .mk (fun v => C (retainedVertex R geometry sites independent a v)) ?_
  intro u v adjacent
  have edge := FanHoleStar.edge_preserved_away R (sites a).dart geometry
    (sites a).arity (sites a).allowed (sites a).boundary
    (u.property a) (v.property a) adjacent
  have first : FanHoleStar.vertexLabel (n := FanHoleStencil.size (sites a).hexagon)
      R (sites a).dart u.val = (retainedVertex R geometry sites independent a u).val :=
    Subtype.ext (FanHoleStar.label_retained R (sites a).dart ⟨u.val,u.property a⟩)
  have second : FanHoleStar.vertexLabel (n := FanHoleStencil.size (sites a).hexagon)
      R (sites a).dart v.val = (retainedVertex R geometry sites independent a v).val :=
    Subtype.ext (FanHoleStar.label_retained R (sites a).dart ⟨v.val,v.property a⟩)
  rw [first,second] at edge
  exact C.valid edge

variable [Fintype I] [DecidableEq I]

include geometry independent

/-- The selection hypothesis is a joint geometric parity equation, not a
colouring or a supplied reduction history. -/
theorem retained_three_colourable (cancel : Cancel sites) :
    ((rotationPrimalGraph R).induce (Kept sites)).Colorable 3 := by
  generalize count : Fintype.card I = k
  induction k using Nat.strong_induction_on generalizing V E I with
  | h k ih =>
    rcases isEmpty_or_nonempty I with empty | inhabited
    · letI : IsEmpty I := empty
      have even : EvenDegrees R := by
        intro v
        have valid := cancel v (fun i => isEmptyElim i)
        simp only [Finset.univ_eq_empty,Finset.sum_empty,Nat.add_zero] at valid
        exact Nat.even_iff.mpr valid
      obtain ⟨C⟩ := EulerianColouring.three_colourable R geometry even
      exact ⟨.mk (fun v => C v.val) (fun adjacent => C.valid adjacent)⟩
    · letI : Nonempty I := inhabited
      let a : I := Classical.choice inhabited
      have smaller : Fintype.card (Remaining a) < k := by
        rw [← count]
        exact Fintype.card_subtype_lt (x := a) (by simp)
      obtain ⟨C⟩ := ih (Fintype.card (Remaining a)) smaller
        ((sites a).fill geometry) ((sites a).sphere geometry)
        (remaining sites geometry independent a)
        (remaining_independent sites geometry independent a)
        (remaining_cancel sites geometry independent cancel a) rfl
      exact ⟨pullback R geometry sites independent a C⟩

/-- All selected centres receive one fourth colour, while the retained graph
uses a single three-colouring obtained from the native filling induction. -/
theorem four_colourable (cancel : Cancel sites) : (rotationPrimalGraph R).Colorable 4 := by
  have kept : ((rotationPrimalGraph R).induce ((Kept sites)ᶜᶜ)).Colorable 3 := by
    have equal : (Kept sites)ᶜᶜ = Kept sites := by ext v; simp
    rw [equal]
    exact retained_three_colourable R geometry sites independent cancel
  have separate : ∀ u ∈ (Kept sites)ᶜ, ∀ v ∈ (Kept sites)ᶜ,
      ¬ (rotationPrimalGraph R).Adj u v := by
    intro u hu v hv
    change ¬ ∀ i, u ≠ (sites i).hub at hu
    change ¬ ∀ i, v ≠ (sites i).hub at hv
    push Not at hu hv
    obtain ⟨i,rfl⟩ := hu
    obtain ⟨j,rfl⟩ := hv
    by_cases same : i = j
    · subst j
      exact SimpleGraph.irrefl _
    · exact (independent same).2
  exact ⟨IndependentThreeColourExtension.reconstruct (rotationPrimalGraph R)
    (Kept sites)ᶜ separate kept.some⟩

end
end FourColor.FanHoleBatch
