import MettapediaFourColor.StraightPoleMidpoint

/-!
# A bare pentagon gives an edge between two middles
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

variable [Finite W] (geo : WheelGeometricDomain.Data R) {v w p q r : W}

omit [Finite W] in
/-- A cyclic list of five labels with no repetitions two places apart
has three successive, pairwise different labels. -/
theorem three_labels (z : Fin 5 → W) (skip : ∀ i, z i ≠ z (i+2)) :
    ∃ i, z (i+1) ≠ z i ∧ z (i+1) ≠ z (i+2) := by
  by_contra! h
  have step (i : Fin 5) : z i = z (i+1) → z (i+2) = z (i+2+1) := by
    intro eq
    have f := h (i+1)
    rw [show i+1+1 = i+2 by abel,show i+1+2 = i+2+1 by abel] at f
    exact f (fun same => skip i (eq.trans same.symm))
  have no (i : Fin 5) : z i ≠ z (i+1) := by
    intro e
    have a := step (i+2) (step i e)
    have b := step (i+2+2) a
    have eq : i+2+2+2 = i+1 := (by decide +kernel : ∀ j : Fin 5, j+2+2+2 = j+1) i
    rw [eq,show i+1+1 = i+2 by abel] at b
    exact skip i (e.trans b)
  exact no 1 (h 0 (no 0).symm)

include geo in
theorem marked_five (openR : OpenRims G) (cover : Covered G)
    (five : G.degree x = 5) : Touch G x := by
  by_contra bare
  have pos : 0 < G.degree x := by omega
  obtain ⟨v,e⟩ := (G.degree_pos_iff_exists_adj x).mp pos
  let d : G.Dart := ⟨(x,v),e⟩
  let u := fun i : Fin 5 => WheelNeighborhood.neighbor R d i
  have link (i) : G.Adj x (u i) := WheelNeighborhood.adjacent R d i
  choose z a b using fun i => sees cover five bare (link i)
  have cycle := WheelNeighborhood.rim_adj_iff R d geo.triangular geo.cyclic (n := 5)
    five (by decide) geo.triangle_facial
  have skip : ∀ i, z i ≠ z (i+2) := by
    intro i eq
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
  obtain ⟨i,ne,other⟩ := three_labels z skip
  have edge (j) : G.Adj (u j) (u (j+1)) := by
    apply (cycle _ _).mpr
    exact .inl (by fin_cases j <;> rfl)
  have f : G.Adj (u (i+1)) (u (i+2)) := by
    rw [show i+2 = i+1+1 by abel]
    exact edge _
  have small : G.degree (u (i+1)) ≤ 6 :=
    le_of_not_gt fun h => bare ⟨_,link _,h⟩
  apply skip i
  exact (openR _ (b (i+1)).1).2 _ _
    ⟨ne,(b i).1,.cons (a _).symm (.cons (edge i).symm (.cons (a i) .nil)),by simp⟩
    ⟨other,(b _).1,.cons (a _).symm (.cons f (.cons (a _) .nil)),by simp⟩
    ⟨_,_,_,_,(a (i+1)).symm,(link _).symm,small,by omega,(a i).symm,edge i,(link _).symm,
      (a _).symm,f.symm,(link _).symm⟩

end
end FourColor.Augment.Local.Straight.Surround
