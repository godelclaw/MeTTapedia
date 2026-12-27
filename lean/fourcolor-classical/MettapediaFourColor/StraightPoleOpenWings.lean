import MettapediaFourColor.StraightPoleSideDegree

/-!
# The pair either opens on one side or exposes both wings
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

include geo in
theorem open_wings (cov : Covered G) (apart : ApartAt G v)
    (vw : G.Adj v w) (large : 7 ≤ G.degree w)
    {u : Fin 7 → W} (a : SevenRow R v w u) :
    ShortWing R ∨ ∃ x b s t, MiddleStar R v w u x b s t := by
  have rot {i j k} (h : Corner R i j k) := Corner.rotate R geo.triangular h
  have high : 7 ≤ G.degree v := a.size.ge
  obtain ⟨b,x,_,dx,xb,join,far⟩ :=
    distant geo cov apart vw large high (a.turn 3) a.pair.2 a.pair.1
  have aq : Corner R (u 4) v (u 3) := rot (rot (a.turn 3))
  have qx : Corner R (u 4) (u 3) x := rot join
  have la : Corner R (u 4) (u 5) v := rot (a.turn 4)
  have ar : Corner R (u 3) v (u 2) := rot (rot (a.turn 2))
  have xp : Corner R (u 3) x (u 4) := rot (rot join)
  have pa : Corner R (u 3) (u 4) v := rot (a.turn 3)
  obtain ⟨s,xs,sl⟩ := finish_five geo a.pair.2 la aq qx
  obtain ⟨t,rt,tx⟩ := finish_five geo a.pair.1 xp pa ar
  have vp := (a.turn 4).1
  have vq := (a.turn 3).1
  rcases side_degree geo apart vw large far vp sl.1 (rot xs).1.symm xb with ds|ds
  · exact .inl (short_wing geo a.pair.2 aq qx xs sl a.size dx ds (.inl ⟨a.pair.1,a.left.2⟩))
  rcases side_degree geo apart vw large far vq tx.1 (rot tx).1 xb with dt|dt
  · exact .inl (short_wing geo a.pair.1 ar rt tx xp a.size dt dx (.inr ⟨a.right.2,a.pair.2⟩))
  have outer := fifth_place geo dx (rot xs) join (rot (rot tx)) xb
    (far_miss vw far vp) (far_miss vw far vq)
  exact .inr ⟨x,b,s,t,a,⟨dx,ds,dt⟩,far,join,⟨xs,sl⟩,⟨rt,tx⟩,outer⟩

end
end FourColor.Augment.Local.Straight.Surround
