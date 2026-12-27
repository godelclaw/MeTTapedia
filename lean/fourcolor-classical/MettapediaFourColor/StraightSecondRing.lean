import MettapediaFourColor.StraightHexWheel

/-!
# The second neighbours of a pentagon with no large neighbour
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

def Covered (G : SimpleGraph W) [G.LocallyFinite] :=
  ∀ ⦃x y⦄, G.degree x = 5 → G.Adj x y → G.degree y ≤ 6 →
    ∃ z, G.Adj y z ∧ 7 ≤ G.degree z

def Touch (G : SimpleGraph W) [G.LocallyFinite] (x : W) :=
  ∃ z, G.Adj x z ∧ 7 ≤ G.degree z

def Two (G : SimpleGraph W) [G.LocallyFinite] (x z : W) :=
  7 ≤ G.degree z ∧ x ≠ z ∧ ¬G.Adj x z ∧ ∃ u, G.Adj x u ∧ G.Adj u z

theorem sees (cover : Covered G) (five : G.degree x = 5) (bare : ¬Touch G x)
    (link : G.Adj x y) : ∃ z, G.Adj y z ∧ Two G x z := by
  have sm : G.degree y ≤ 6 := by
    by_contra! h
    exact bare ⟨y,link,h⟩
  obtain ⟨z,e,d⟩ := cover five link sm
  refine ⟨z,e,d,?_,fun l => bare ⟨z,l,d⟩,y,link,e⟩
  intro eq
  subst z
  omega

variable [Finite W]

/-- Each neighbour sees a large face. Two nonconsecutive neighbours
cannot choose the same one, since this would leave a chordless square. -/
theorem ring (geo : WheelGeometricDomain.Data R) (cover : Covered G)
    (five : G.degree x = 5) (bare : ¬Touch G x) :
    ∃ z : Fin 5 → W, (∀ i, Two G x (z i)) ∧ (∀ i, z i ≠ z (i+2)) ∧
      ∀ i, ∃ u v, G.Adj (z i) u ∧ G.Adj u v ∧ G.Adj v (z (i+1)) := by
  have pos : 0 < G.degree x := by omega
  obtain ⟨v,e⟩ := (G.degree_pos_iff_exists_adj x).mp pos
  let d : G.Dart := ⟨(x,v),e⟩
  let u := fun i : Fin 5 => WheelNeighborhood.neighbor R d i
  have link (i) : G.Adj x (u i) := WheelNeighborhood.adjacent R d i
  choose z a b using fun i => sees cover five bare (link i)
  have cycle := WheelNeighborhood.rim_adj_iff R d geo.triangular geo.cyclic (n := 5)
    five (by decide) geo.triangle_facial
  refine ⟨z,b,?_,?_⟩
  · intro i eq
    have ne : u i ≠ u (i+2) := by
      intro h
      have := WheelNeighborhood.neighbor_injective R d geo.cyclic (n := 5) five
        (by decide) h
      exact (show ∀ j : Fin 5, j ≠ j+2 by decide +kernel) i this
    have l := geo.four_cycle_chord _ _ _ _ (link i) (a i)
      (show G.Adj (z i) (u (i+2)) by rw [eq]; exact (a _).symm)
      (link (i+2)).symm (b i).2.1 ne
    have f := (cycle i (i+2)).mp (l.resolve_left (b i).2.2.1)
    fin_cases i <;> exact absurd f (by decide +kernel)
  intro i
  refine ⟨_,_,(a i).symm,(cycle i (i+1)).mpr (.inl ?_),a _⟩
  fin_cases i <;> rfl

end
end FourColor.Augment.Local.Straight.Surround
