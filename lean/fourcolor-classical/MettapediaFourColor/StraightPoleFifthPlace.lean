import MettapediaFourColor.StraightPoleDistant

/-!
# Complete a pentagonal rotation at its remaining site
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

open Port.Wheel.Parallel.Wings
variable {a b c f e : W}
include geo

theorem five_sites (d : G.degree v = 5)
    (ab : Corner R v a b) (bc : Corner R v b c) (cf : Corner R v c f) :
    let k : G.Dart := ⟨(v,a),ab.1⟩
    let u : Fin 5 → W := WheelNeighborhood.neighbor R k
    u 1 = b ∧ u 2 = c ∧ u 3 = f ∧ Corner R v f (u 4) ∧ Corner R v (u 4) a := by
  intro k u
  have link (i : Fin 5) : Corner R v (u i) (u (i+1)) :=
    WheelNeighborhood.corner R k geo.cyclic d (by decide) i
  have one : u 1 = b := distinct_next R (link 0) ab
  have two : u 2 = c := distinct_next R (one ▸ link 1 : Corner R v b (u 2)) bc
  have three : u 3 = f := distinct_next R (two ▸ link 2 : Corner R v c (u 3)) cf
  exact ⟨one,two,three,three ▸ link 3,link 4⟩

theorem finish_five (d : G.degree v = 5)
    (ab : Corner R v a b) (bc : Corner R v b c) (cf : Corner R v c f) :
    ∃ t, Corner R v f t ∧ Corner R v t a :=
  ⟨_,(five_sites geo d ab bc cf).2.2.2⟩

theorem fifth_place (d : G.degree v = 5)
    (ab : Corner R v a b) (bc : Corner R v b c) (cf : Corner R v c f)
    (ve : G.Adj v e) (af : ¬G.Adj b e) (bf : ¬G.Adj c e) :
    Corner R v f e ∧ Corner R v e a := by
  obtain ⟨x,fx,xa⟩ := finish_five geo d ab bc cf
  have cover : ∀ t, G.Adj v t → t = a ∨ t = b ∨ t = c ∨ t = f ∨ t = x := by
    let k : G.Dart := ⟨(v,a),ab.1⟩
    let u : Fin 5 → W := WheelNeighborhood.neighbor R k
    obtain ⟨one,two,three,_,last⟩ := five_sites geo d ab bc cf
    have four : u 4 = x := turn_back geo last xa
    intro t vt
    obtain ⟨i,rfl⟩ := WheelNeighborhood.covers R k geo.cyclic (n := 5) d vt
    fin_cases i
    · exact .inl rfl
    · exact .inr (.inl one)
    · exact .inr (.inr (.inl two))
    · exact .inr (.inr (.inr (.inl three)))
    · exact .inr (.inr (.inr (.inr four)))
  rcases cover _ ve with rfl|rfl|rfl|rfl|rfl
  · exact (af (Corner.rotate R geo.triangular ab).1.symm).elim
  · exact (bf (Corner.rotate R geo.triangular bc).1.symm).elim
  · exact (af (Corner.rotate R geo.triangular bc).1).elim
  · exact (bf (Corner.rotate R geo.triangular cf).1).elim
  exact ⟨fx,xa⟩

end
end FourColor.Augment.Local.Straight.Surround
