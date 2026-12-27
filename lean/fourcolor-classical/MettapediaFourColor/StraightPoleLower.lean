import MettapediaFourColor.StraightPoleUpper

/-!
# Four different large vertices two steps from each bare pentagon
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
theorem lower_incidence [Fintype W] (cov : Covered G)
    (free : NoTriangle G) (hp : BareFive G p) :
    4 ≤ ((LargeFaces G).filter (Via G p)).card := by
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
  let F := fun i => FreeEdge G (u i) (u (i + 1))
  have distinct (i) (t : F i) : z i ≠ z (i + 1) :=
    fun h => t _ (a i) (h.symm ▸ a (i + 1)) (b i).1
  obtain ⟨i,l,m,r⟩ := rim_run geo cov free five hp.2 d rfl
  have ab := distinct i l
  have bc := distinct (i + 1) m
  have ce := distinct (i + 2) r
  have be := skip (i + 1)
  have ae := (skip (i + 3)).symm
  rw [show i + 1 + 1 = i + 2 by abel] at bc
  rw [show i + 2 + 1 = i + 3 by abel] at ce
  rw [show i + 1 + 2 = i + 3 by abel] at be
  rw [(by decide +kernel : ∀ j : Fin 5, j + 3 + 2 = j) i] at ae
  let S : Finset W := {z i,z (i + 1),z (i + 2),z (i + 3)}
  have size : S.card = 4 := by simp [S,ab,bc,ce,be,ae,skip i]
  have yes (j) : z j ∈ (LargeFaces G).filter (Via G p) :=
    Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,(b j).1⟩,
      _,(a j).symm,(link j).symm⟩
  rw [← size]
  apply Finset.card_le_card
  intro x t
  simp only [S,Finset.mem_insert,Finset.mem_singleton] at t
  rcases t with rfl|rfl|rfl|rfl <;> exact yes _

end
end FourColor.Augment.Local.Straight.Surround
