import MettapediaFourColor.StraightPoleLastSite

/-!
# Every bare pentagon at distance two has a last position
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

open Fin.NatCast
variable {n : ℕ}

omit [Finite W] [G.LocallyFinite] in
theorem not_three (i : Index n) : i ≠ i + 1 + 1 + 1 := by
  intro h
  have e : (0 : Index n) = 1 + 1 + 1 := by
    apply add_left_cancel (a := i)
    rwa [add_zero,← add_assoc,← add_assoc]
  have k := congrArg Fin.val e
  simp only [Fin.val_zero,Fin.val_add,Fin.val_one] at k
  rw [Nat.mod_eq_of_lt (by omega : 1 + 1 < n + 5),
    Nat.mod_eq_of_lt (by omega : 1 + 1 + 1 < n + 5)] at k
  omega

def Via (G : SimpleGraph W) (p a : W) := ∃ z, G.Adj a z ∧ G.Adj z p

include geo in
theorem last_for (d : G.Dart) (deg : G.degree d.fst = n + 5)
    (high : 7 ≤ G.degree d.fst) (hp : BareFive G p) (h : Via G p d.fst) :
    let z := (petal R d : Index n → W)
    ∃ i, LastSite G (z i) (z (i + 1)) ∧ G.Adj (z i) p := by
  intro z
  obtain ⟨y,e,f⟩ := h
  obtain ⟨i,hi⟩ := WheelNeighborhood.covers R d geo.cyclic (n := n + 5) deg e
  have first : G.Adj (z i) p := by rwa [show z i = y from hi]
  by_cases s : G.Adj (z (i + 1)) p
  · refine ⟨i + 1,⟨p,hp,s,?_⟩,s⟩
    intro t
    have ne : z i ≠ z (i + 1 + 1) := by
      intro eq
      have g := petal_injective R d geo.cyclic deg eq
      exact steps (i + 1) (by rwa [show i + 1 - 1 = i by abel])
    have cut := geo.four_cycle_chord _ _ _ _ (petal_adjacent R d i) first t.symm
      (petal_adjacent R d (i + 1 + 1)).symm (by
        intro same
        have := hp.1
        rw [same] at high
        omega) ne
    have a := cut.resolve_left fun l => hp.2 ⟨_,l.symm,high⟩
    have edge := petal_edge_iff R d geo.cyclic (n := n) deg geo.triangular geo.triangle_facial
    rcases (edge i (i + 1 + 1)).mp a with a|a
    · exact (edge (i + 1) (i + 1) |>.mpr (.inl a.symm)).ne rfl
    exact not_three i a
  exact ⟨i,⟨p,hp,first,s⟩,first⟩

end
end FourColor.Augment.Local.Straight.Surround
