import MettapediaFourColor.StraightPoleFourSparse

/-!
# A condition measured before decomposition
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

variable [Fintype W] (geo : WheelGeometricDomain.Data R) {v w p q r : W}

open Port.Height.Flood

attribute [local instance] Classical.propDecidable

variable {a b z t : W}

variable {c u : W}


open Port.Wheel Parallel Ternary

def ChoiceLimit (G : SimpleGraph W) [G.LocallyFinite] (n : ℕ) :=
  ∀ t ⊆ LargeFaces G, Separate G t → t.card ≤ n

theorem limit_of_cliques {n : ℕ} (label : W → Fin n)
    (edges : ∀ a ∈ LargeFaces G, ∀ b ∈ LargeFaces G, a ≠ b → label a = label b → G.Adj a b) :
    ChoiceLimit G n := by
  intro t sub sep
  have inj : Set.InjOn label t := by
    intro x hx y hy eq
    exact of_not_not fun ne => sep _ hx _ hy (edges _ (sub hx) _ (sub hy) ne eq)
  have := Finset.card_le_univ (t.image label)
  rwa [Finset.card_image_of_injOn inj,Fintype.card_fin] at this

def ThreeIndependent (G : SimpleGraph W) (s : Finset W) :=
  ∀ t ⊆ s, Separate G t → t.card ≤ 3

def ThreeLargeChoices (G : SimpleGraph W) [G.LocallyFinite] :=
  ThreeIndependent G (LargeFaces G)

theorem choices_sparse (few : ThreeLargeChoices G) :
    ThreeIndependent G (sparseLarge G) :=
  fun t m h => few t (m.trans (Finset.filter_subset _ _)) h

/-- Edges between the three parts are unrestricted. -/
theorem three_cliques (label : W → Fin 3)
    (edges : ∀ a ∈ LargeFaces G, ∀ b ∈ LargeFaces G, a ≠ b → label a = label b → G.Adj a b) :
    ThreeLargeChoices G := limit_of_cliques label edges

end
end FourColor.Augment.Local.Straight.Surround
