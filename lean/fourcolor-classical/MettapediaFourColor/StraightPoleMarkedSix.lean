import MettapediaFourColor.StraightPoleUnshared
import MettapediaFourColor.LocalPortStairSupply

/-!
# Reading two successive marks from the opposite corner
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


open Port.Dual.Moment Port.Wheel.Parallel ExceptionalCoreCollision Fin.NatCast
include geo

theorem read_six (hex : G.degree z = 6) (c : Corner R z t a) :
    ∃ y x b u, RimAt R z ![a,t,y,x,b,u] := by
  obtain ⟨s,row,s0,s1⟩ := RimAt.start geo hex c
  have eq : s = ![a,t,s 2,s 3,s 4,s 5] := by
    funext j
    fin_cases j <;> first | rfl | assumption
  rw [eq] at row
  exact ⟨_,_,_,_,row⟩

theorem singleton_row (high : 7 ≤ G.degree a) (hex : G.degree t = 6)
    (turn : Corner R t a z) (hq : BareFive G q) (tq : G.Adj t q)
    (miss : ∀ u, G.Adj t u → G.Adj u a → ¬G.Adj u q) :
    ∃ y e f, RimAt R t ![y,z,a,e,f,q] := by
  obtain ⟨e,f,r,y,row⟩ := read_six geo hex turn
  have aq : a ≠ q := by rintro rfl; have := hq.1; omega
  have off : ¬G.Adj a q := fun h => hq.2 ⟨_,h.symm,high⟩
  have er : r = q := by
    obtain ⟨k,h⟩ := row.covers tq
    fin_cases k
    · have h' : z = q := h
      exact (off (h' ▸ (row.edge geo.triangular 0 : G.Adj z a).symm)).elim
    · exact (aq h).elim
    · have h' : e = q := h
      exact (off (h' ▸ (row.edge geo.triangular 1 : G.Adj a e))).elim
    · have h' : f = q := h
      exact (miss e (row.spoke 2) (row.edge geo.triangular 1).symm
        (h' ▸ (row.edge geo.triangular 2 : G.Adj e f))).elim
    · exact h
    · have h' : y = q := h
      exact (miss z turn.2.1 (row.edge geo.triangular 0)
        (h' ▸ (row.edge geo.triangular 5 : G.Adj y z).symm)).elim
  subst r
  have shift : (fun i : Fin 6 => (![z,a,e,f,q,y] : Fin 6 → W) (i+5)) = ![y,z,a,e,f,q] := by
    funext i; fin_cases i <;> rfl
  have r := row.add 5
  rw [shift] at r
  exact ⟨_,_,_,r⟩

end
end FourColor.Augment.Local.Straight.Surround
