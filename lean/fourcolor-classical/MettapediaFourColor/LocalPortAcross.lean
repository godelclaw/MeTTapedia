import MettapediaFourColor.LocalPortTileCharge

/-!
# Distinct and independent destinations across a flanked six

Suppose a high vertex y meets a six x. The two sides of yx
have degree five and pay nothing, so neither meets another high.
Any second high neighbour z of x must lie opposite y. A chord
of a four-cycle rules out a second intermediate vertex between
y and z. Two destinations from y cannot be adjacent, because
an exterior edge would have to be supported on a common petal.
-/

namespace FourColor.Augment.Local.Port.Wheel.Budget
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
open CurvatureSixStarSupply
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {V : Type} {G : SimpleGraph V} [G.LocallyFinite] {R : Data G}
  {x y z u v : V}

structure Clear [Fintype V] (G : SimpleGraph V) [G.LocallyFinite] (y x : V) : Prop where
  edge : G.Adj y x
  six : G.degree x = 6
  sides : ∀ a, G.Adj x a → G.Adj y a → G.degree a = 5 ∧ fee G y a = 0

structure Across (G : SimpleGraph V) [G.LocallyFinite] (y x z : V) : Prop where
  first : G.Adj y x
  second : G.Adj x z
  high : 7 ≤ G.degree z
  different : z ≠ y
  far : ¬ G.Adj y z
  sole : ∀ a, G.Adj y a → G.Adj a z → a = x

variable (geo : WheelGeometricDomain.Data R)
include geo

theorem cross_of_clear [Fintype V] (hi : 7 ≤ G.degree y) (a : Clear G y x)
    (link : G.Adj x z) (ne : z ≠ y) (tall : 7 ≤ G.degree z) : Across G y x z := by
  have far : ¬G.Adj y z := by
    intro e
    have := (a.sides z link e).1
    omega
  refine ⟨a.edge,link,tall,ne,far,?_⟩
  intro b first second
  by_contra diff
  have xb := (geo.four_cycle_chord _ _ _ _ a.edge link second.symm first.symm
    ne.symm (Ne.symm diff)).resolve_left far
  obtain ⟨five,free⟩ := a.sides _ xb first
  have := fee_one G five first.symm hi second tall ne.symm
  omega

theorem Across.opposite [Finite V] (a : Across G y x z) (six : G.degree x = 6) :
    petal R (⟨(x,y),a.first.symm⟩ : G.Dart) (3 : Index 1) = z := by
  let d : G.Dart := ⟨(x,y),a.first.symm⟩
  have deg : G.degree d.fst = 1+5 := six
  let p := petal R d (n := 1)
  have anchor : p 0 = y := by
    change (WheelNeighborhood.around R d 0).snd = _
    rw [WheelNeighborhood.around,pow_zero]
    rfl
  have along (i j : Index 1) (e : i = j+1 ∨ j = i+1) : G.Adj (p i) (p j) :=
    (petal_edge_iff R d geo.cyclic deg geo.triangular geo.triangle_facial i j).mpr e.symm
  obtain ⟨i,hi⟩ := WheelNeighborhood.covers R d geo.cyclic deg a.second
  change p i = z at hi
  have eq : i = 3 := by
    have side (j : Index 1) (e : 0 = j+1 ∨ j = 0+1) (f : j = i+1 ∨ i = j+1) : False := by
      have m := a.sole (p j) (anchor ▸ along _ _ e) (hi ▸ along _ _ f)
      exact (show G.Adj x (p j) from petal_adjacent R d j).ne m.symm
    by_contra h
    have test : ∀ k : Index 1, k ≠ 3 → k = 0 ∨ (0 = k+1 ∨ k = 0+1) ∨
        ∃ j, (0 = j+1 ∨ j = 0+1) ∧ (j = k+1 ∨ k = j+1) := by decide +kernel
    rcases test i h with rfl|e|⟨j,e,f⟩
    · exact a.different (hi.symm.trans anchor)
    · exact a.far (anchor ▸ hi ▸ along _ _ e)
    exact side j e f
  exact eq ▸ hi

theorem Across.unique [Finite V] (a : Across G y x z) (b : Across G y x v)
    (six : G.degree x = 6) : z = v :=
  (a.opposite geo six).symm.trans (b.opposite geo six)

theorem Across.independent (a : Across G y x z) (b : Across G y u v)
    (ne : x ≠ u) : ¬G.Adj z v := by
  intro e
  obtain ⟨f,h,k,l⟩ := GeometricWheelIndependentHats.shared_neighbour R geo
    a.first b.first a.second b.second e a.far b.far
  exact ne ((a.sole f h k).symm.trans (b.sole f h l))

end
end FourColor.Augment.Local.Port.Wheel.Budget
