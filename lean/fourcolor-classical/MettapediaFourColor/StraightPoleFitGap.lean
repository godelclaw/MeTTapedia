import MettapediaFourColor.StraightPoleGapLone
import MettapediaFourColor.LocalPortTernaryGap
import MettapediaFourColor.StraightPoleHotFit

/-!
# Read a heptagon gap as an upper profile on its hexagon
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

open Port.Wheel Parallel.Ternary
include geo in
theorem fit_gap (cov : Covered G) (apart : ApartAt G v)
    (dv : G.degree v = 7)
    (vp : G.Adj v p) (vy : G.Adj v y) (vq : G.Adj v q)
    (yp : G.Adj y p) (yq : G.Adj y q) (ne : p ≠ q)
    (dp : G.degree p = 5) (dy : G.degree y = 6) (dq : G.degree q = 5) :
    FitsRim R y := by
  let d : G.Dart := ⟨(y,v),vy.symm⟩
  let z : Fin 6 → W := WheelNeighborhood.neighbor R d
  have cycle := WheelNeighborhood.rim_adj_iff R d geo.triangular geo.cyclic (n := 6)
    dy (by decide) geo.triangle_facial
  have inj := WheelNeighborhood.neighbor_injective R d geo.cyclic (n := 6) dy (by decide)
  have low (i : Fin 6) (e : i ≠ 0) : G.degree (z i) ≤ 6 :=
    gap_lone geo cov apart vp vy vq yp yq ne dp dy dq
      (WheelNeighborhood.adjacent R d i) (fun h => e (inj h.symm))
  let N := @WheelNeighborhood.next 6 (by decide)
  have ends : ∀ i j : Fin 6, i ≠ j → i = N 0 ∨ 0 = N i → j = N 0 ∨ 0 = N j →
      (i = 1 ∧ j = 5) ∨ (i = 5 ∧ j = 1) := by unfold N; decide +kernel
  obtain ⟨i,hi⟩ := WheelNeighborhood.covers R d geo.cyclic (n := 6) dy yp
  obtain ⟨j,hj⟩ := WheelNeighborhood.covers R d geo.cyclic (n := 6) dy yq
  have pair : G.degree (z 1) = 5 ∧ G.degree (z 5) = 5 := by
    subst p q
    rcases ends i j (fun e => ne (e ▸ rfl)) ((cycle 0 i).mp vp) ((cycle 0 j).mp vq)
      with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨dp,dq⟩
    exact ⟨dq,dp⟩
  refine ⟨d,1,11,inferInstance,gap,rfl,dy,gap_order,gap_repair,?_⟩
  intro i
  fin_cases i
  · exact dv.le
  · exact pair.2.le
  · exact low 4 (by decide)
  · exact low 3 (by decide)
  · exact low 2 (by decide)
  · exact pair.1.le

end
end FourColor.Augment.Local.Straight.Surround
