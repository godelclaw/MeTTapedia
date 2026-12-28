import MettapediaFourColor.StraightPoleFivePrices

/-!
# The odd link forces four incidences per bare pentagon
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


open Fin.NatCast

include geo in
theorem pentagon_share (cov : Covered G) (hp : BareFive G p) :
    8 ≤ ∑ z ∈ G.neighborFinset p, halfShare G z := by
  obtain ⟨x,e⟩ := (degree_pos_iff_exists_adj (G := G) (v := p)).mp
    (by rw [hp.1]; decide)
  let d : G.Dart := ⟨(p,x),e⟩
  have deg : G.degree d.fst = 0 + 5 := hp.1
  let z : Fin 5 → W := petal R d (n := 0)
  have link : ∀ i j, G.Adj (z i) (z j) ↔ j = i + 1 ∨ i = j + 1 :=
    petal_edge_iff R d geo.cyclic (n := 0) deg geo.triangular geo.triangle_facial
  have pz (i) : G.Adj p (z i) := petal_adjacent R d _
  have edge (i) : G.Adj (z i) (z (i+1)) := (link _ _).mpr (.inl rfl)
  have sides (i) (t) (pt : G.Adj p t) (zt : G.Adj (z i) t) :
      t = z (i-1) ∨ t = z (i+1) := by
    obtain ⟨j,rfl⟩ := WheelNeighborhood.covers R d geo.cyclic (n := 5) hp.1 pt
    rcases (link i j).mp zt with h|h
    · exact .inr (congrArg z h)
    · exact .inl (congrArg z (by rw [h,add_sub_cancel_right]))
  let b (i : Fin 5) := TwinSide G p (z i) (z (i+1))
  have after (i) (pair : b i) : HighSide G (z (i+1)) (z (i+1+1)) :=
    high_opposite geo cov hp (pz _) (pz _) (edge i).symm pair.swap
      (by simpa only [add_sub_cancel_right] using sides (i+1))
  have before (i) (pair : b i) : HighSide G (z i) (z (i-1)) :=
    high_opposite geo cov hp (pz _) (pz _) (edge i) pair
      (fun t a c => (sides i t a c).symm)
  change 8 ≤ ∑ z ∈ G.neighborFinset d.fst, halfShare G z
  rw [sum_petals (R := R) (n := 0) d deg geo.cyclic]
  apply pentagon_prices (fun i => halfShare G (z i)) b
  · intro i bi bj
    exact not_high_side geo cov hp (pz _) (pz _) (edge _) bj (after i bi)
  · intro i
    unfold halfShare
    split_ifs <;> decide
  · intro i l r
    apply private_share geo cov hp (pz _)
    intro t pt zt pair
    rcases sides i t pt zt with h|h
    · rw [h] at pair
      apply l
      simpa only [b,sub_add_cancel] using pair.swap
    · rw [h] at pair
      exact r pair
  · intro i l r
    have left := after _ l
    have right := before _ r
    simp only [sub_add_cancel] at left
    simp only [add_sub_cancel_right] at right
    refine flank_share geo hp (pz _) (pz _) ?_ ?_ left right
    · exact fun h => (by decide : ∀ i : Fin 5, i - 1 ≠ i + 1) i
        (petal_injective R d geo.cyclic deg h)
    · rw [link]
      exact (by decide : ∀ i : Fin 5, ¬(i+1 = i-1+1 ∨ i-1 = i+1+1)) i

end
end FourColor.Augment.Local.Straight.Surround
