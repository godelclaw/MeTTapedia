import MettapediaFourColor.StraightPoleStripSpace

/-!
# Every bare pentagon makes two distinct demands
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

open Port.Dual.Moment ExceptionalCoreCollision BentStrip Fin.NatCast

variable (h : StripGuards R) {s e : W}
include geo h

/-- A common edge of the two rims. Its endpoints are ordered only
locally, so the two rims may be read in opposite directions. -/
def SharedRim (G : SimpleGraph W) (p a : W) :=
  ∃ c z, G.Adj p c ∧ G.Adj p z ∧ G.Adj c z ∧ G.Adj a c ∧ G.Adj a z

theorem two_demands (hp : BareFive G p) :
    ∃ a b, 7 ≤ G.degree a ∧ 7 ≤ G.degree b ∧ a ≠ b ∧ SharedRim G p a ∧ SharedRim G p b := by
  by_contra no
  apply h.sep.no_cross (p := p)
  apply cross_of_alone geo h.cov hp.1 hp.2
  obtain ⟨v,e⟩ := (G.degree_pos_iff_exists_adj p).mp (by rw [hp.1]; decide)
  let d : G.Dart := ⟨(p,v),e⟩
  let u := fun i : Fin 5 => WheelNeighborhood.neighbor R d i
  have link (i) : G.Adj p (u i) := WheelNeighborhood.adjacent R d i
  have cycle := WheelNeighborhood.rim_adj_iff R d geo.triangular geo.cyclic (n := 5)
    hp.1 (by decide) geo.triangle_facial
  have edge (i) : G.Adj (u i) (u (i+1)) :=
    (cycle _ _).mpr (.inl (by fin_cases i <;> rfl))
  apply alone_of_run geo hp.1 d rfl
  apply free_run
  intro i miss b b₁ b₂ hb
  apply miss
  intro a a₁ a₂ ha
  have ne : a ≠ b := by
    rintro rfl
    have diff : u i ≠ u (i+2) := by
      intro eq
      exact (by decide +kernel : ∀ j : Fin 5, j ≠ j+2) i
        (WheelNeighborhood.neighbor_injective R d geo.cyclic (n := 5) hp.1 (by decide) eq)
    have chord := geo.four_cycle_chord _ _ _ _ (link i) a₁ b₁.symm (link _).symm
      (by intro eq; have := hp.1; rw [eq] at this; omega) diff
    have f := (cycle i (i+2)).mp (chord.resolve_left (fun e => hp.2 ⟨_,e,ha⟩))
    fin_cases i <;> exact absurd f (by decide +kernel)
  exact no ⟨a,b,ha,hb,ne,⟨_,_,link _,link _,edge i,a₁.symm,a₂.symm⟩,
    ⟨_,_,link _,link _,edge (i+2),b₁.symm,b₂.symm⟩⟩

end
end FourColor.Augment.Local.Straight.Surround
