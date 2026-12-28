import MettapediaFourColor.StraightPoleUpper

/-!
# Three different large vertices two steps from each bare pentagon
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

variable (geo : WheelGeometricDomain.Data R) {v w p q r : W}

open Port.Height.Flood

attribute [local instance] Classical.propDecidable

include geo in
theorem lower_three [Fintype W] (cov : Covered G)
    (hp : BareFive G p) :
    3 ≤ ((LargeFaces G).filter (Via G p)).card := by
  classical
  have five := hp.1
  obtain ⟨v,e⟩ := (degree_pos_iff_exists_adj (G := G) (v := p)).mp (by omega)
  let d : G.Dart := ⟨(p,v),e⟩
  let u := fun i : Fin 5 => WheelNeighborhood.neighbor R d i
  have link (i) : G.Adj p (u i) := WheelNeighborhood.adjacent R d i
  choose z a b using fun i => sees cov five hp.2 (link i)
  have cycle := WheelNeighborhood.rim_adj_iff R d geo.triangular geo.cyclic (n := 5)
    five (by decide) geo.triangle_facial
  have skip : ∀ i, z i ≠ z (i + 2) := by
    intro i eq
    have ne : u i ≠ u (i + 2) := by
      intro h
      have := WheelNeighborhood.neighbor_injective R d geo.cyclic (n := 5) five
        (by decide) h
      exact (show ∀ j : Fin 5, j ≠ j + 2 by decide +kernel) i this
    have l := geo.four_cycle_chord _ _ _ _ (link i) (a i)
      (show G.Adj (z i) (u (i + 2)) by rw [eq]; exact (a _).symm)
      (link (i + 2)).symm (b i).2.1 ne
    have f := (cycle i (i + 2)).mp (l.resolve_left (b i).2.2.1)
    fin_cases i <;> exact absurd f (by decide +kernel)
  have yes (j) : z j ∈ (LargeFaces G).filter (Via G p) :=
    Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,(b j).1⟩,
      _,(a j).symm,(link j).symm⟩
  have pick (i j k : Fin 5) (a : z i ≠ z j) (b : z i ≠ z k) (c : z j ≠ z k) :
      3 ≤ ((LargeFaces G).filter (Via G p)).card := by
    let T : Finset W := {z i,z j,z k}
    have size : T.card = 3 := by simp [T,a,b,c]
    rw [← size]
    apply Finset.card_le_card
    intro x h
    simp only [T,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl|rfl <;> exact yes _
  have s : z 0 ≠ z 2 := skip 0
  have t : z 2 ≠ z 4 := skip 2
  by_cases eq : z 4 = z 0
  · have u : z 4 ≠ z 1 := skip 4
    rw [eq] at u
    by_cases m : z 1 = z 2
    · have h : z 1 ≠ z 3 := skip 1
      rw [m] at h
      exact pick 0 2 3 s (skip 3).symm h
    exact pick 0 2 1 s u (Ne.symm m)
  exact pick 0 2 4 s (Ne.symm eq) t

end
end FourColor.Augment.Local.Straight.Surround
