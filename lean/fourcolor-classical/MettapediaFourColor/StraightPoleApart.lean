import MettapediaFourColor.StraightPoleLimit

/-!
# A private pentagon forces the large faces three steps apart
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

def Apart (G : SimpleGraph W) (v w : W) :=
  ¬G.Adj v w ∧ ∀ z, G.Adj v z → ¬G.Adj w z

variable (cov : Covered G) (only : Only G v w)
include geo cov only

theorem private_apart (pv : G.Adj v p) (dp : G.degree p = 5) (away : ¬G.Adj w p) :
    Apart G v w := by
  let e : G.Dart := ⟨(p,v),pv.symm⟩
  let z := WheelNeighborhood.neighbor R e (2 : Fin 5)
  have pz : G.Adj p z := WheelNeighborhood.adjacent R e _
  have far : ¬G.Adj v z := fun a => absurd
    ((WheelNeighborhood.rim_adj_iff R e geo.triangular geo.cyclic (n := 5)
      dp (by decide) geo.triangle_facial 0 2).mp a) (by decide +kernel)
  have ne : v ≠ z := fun h =>
    (show (0 : Fin 5) ≠ 2 by decide) (WheelNeighborhood.neighbor_injective R e geo.cyclic
      (n := 5) dp (by decide) (a₁ := 0) (a₂ := 2) h)
  have wz := beyond cov only pv dp pz ne.symm far away
  have pw : p ≠ w := by
    intro eq
    have high := only.1.2.1
    rw [eq] at dp
    omega
  have vw : ¬G.Adj v w := fun h =>
    (geo.four_cycle_chord _ _ _ _ pv pz wz.symm h.symm ne pw).elim far (fun a => away a.symm)
  refine ⟨vw,?_⟩
  intro u vu wu
  have pu : ¬G.Adj p u := fun h => private_next geo cov only pv vu h dp away wu
  have zu : ¬G.Adj u z := fun h =>
    (geo.four_cycle_chord _ _ _ _ pv pz h.symm vu.symm ne
      (fun s => away (s.symm ▸ wu))).elim far pu
  obtain ⟨c,h₀,h₁,_,h₃,_⟩ := FourColor.ShortBoundary.induced_five pv pz wz.symm wu vu.symm
    (fun s => far s.symm) away zu vw pu
  obtain ⟨f,_,t⟩ := geo.five_filling c
  have vf : G.Adj f v := h₀ ▸ t 0
  have pf : G.Adj f p := h₁ ▸ t 1
  have wf : G.Adj f w := h₃ ▸ t 3
  exact private_next geo cov only pv vf.symm pf.symm dp away wf.symm

end
end FourColor.Augment.Local.Straight.Surround
