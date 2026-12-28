import MettapediaFourColor.StraightPoleStairRemaining

/-!
# A second pentagon across a hexagon must be opposite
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

variable {c d u : W}


/-- Exclusion of the capped wheel. The second tip need not be bare. -/
def NoCap (G : SimpleGraph W) [G.LocallyFinite] :=
  ∀ ⦃b p x y⦄, BareFive G b → G.degree p = 5 → b ≠ p →
    G.Adj b x → G.Adj b y → G.Adj x y → G.Adj x p → G.Adj y p → False

include geo in
theorem opposite_tips (cov : Covered G) (stop : NoCap G)
    (dy : G.degree y = 6) (hb : BareFive G b) (dp : G.degree p = 5)
    (ne : b ≠ p) (yb : G.Adj y b) (yp : G.Adj y p)
    (yz : G.Adj y z) (zb : z ≠ b) (zp : z ≠ p) : G.Adj b z ∨ G.Adj p z := by
  let e : G.Dart := ⟨(y,b),yb⟩
  let N := @WheelNeighborhood.next 6 (by decide)
  let C := fun i j => j = N i ∨ i = N j
  let v : Fin 6 → W := WheelNeighborhood.neighbor R e
  have cyc := WheelNeighborhood.rim_adj_iff R e geo.triangular geo.cyclic (n := 6)
    dy (by decide) geo.triangle_facial
  have see {u} (h : G.Adj y u) := WheelNeighborhood.covers R e geo.cyclic (n := 6) dy h
  obtain ⟨i,rfl⟩ := see yp
  obtain ⟨j,rfl⟩ := see yz
  have far : ¬C 0 i := by
    intro h
    have := bare_hex geo cov hb.1 hb.2 ((cyc _ _).mpr h)
    omega
  have miss (k) (l : C 0 k) (r : C k i) : False :=
    stop hb dp ne yb.symm ((cyc _ _).mpr l) (WheelNeighborhood.adjacent R e k)
      yp ((cyc _ _).mpr r)
  have cut : ∀ i j : Fin 6, i ≠ 0 → ¬ C 0 i → (∀ k, C 0 k → C k i → False) →
      j ≠ 0 → j ≠ i → C 0 j ∨ C i j := by
    unfold C N
    decide +kernel
  exact (cut i j (fun h => ne (congrArg v h.symm)) far miss
    (fun h => zb (congrArg v h)) (fun h => zp (congrArg v h))).imp
      (cyc _ _).mpr (cyc _ _).mpr

end
end FourColor.Augment.Local.Straight.Surround
