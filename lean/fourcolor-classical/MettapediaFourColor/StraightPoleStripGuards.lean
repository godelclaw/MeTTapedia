import MettapediaFourColor.StraightPoleStripSupply
import MettapediaFourColor.StraightPoleGuards
import MettapediaFourColor.StraightPoleAcrossRoute
import MettapediaFourColor.StraightPoleCrossLoad

/-!
# Rim constraints when large vertices have disjoint neighbourhoods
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

structure StripGuards (R : Data G) : Prop where
  sep : SeparateStars G
  cov : Covered G
  guard : Protected G
  stop : NoCap G
  alone : ApartBare G
  closed : NoOpen R
  bad : ∀ v, 7 ≤ G.degree v → ¬FitsRim R v
  balance : (Fives G).card + 6 * (LargeFaces G).card = (Directions G).card + 12
  across : ∀ {w} {l : Fin 6 → W}, G.degree w = 6 → RimAt R w l →
    ∀ j, G.degree (l (1+j)) = 5 → G.degree (l (2+j)) = 6 →
      G.degree (l (3+j)) = 6 → G.degree (l (4+j)) = 5 → False
  short : ∀ {k}, Plate.Chart Stair.frame R k → False
  tip : ∀ {k}, Plate.Chart Tip.frame R k → False
  turn : ∀ {k}, Plate.Chart Turn.frame R k → False

/-- No neighbour of this particular centre lies on another large rim. -/
def SoloAt (G : SimpleGraph W) [G.LocallyFinite] (a : W) :=
  ∀ ⦃b y⦄, 7 ≤ G.degree a → 7 ≤ G.degree b → G.Adj y a → G.Adj y b → a = b

include geo in
theorem SoloAt.lone (sep : SoloAt G a) (high : 7 ≤ G.degree a) : ¬Touch G a := by
  rintro ⟨b,e,h⟩
  let d : G.Dart := ⟨(a,b),e⟩
  have c := WheelNeighborhood.corner R d geo.cyclic (n := G.degree a)
    rfl (by omega) ⟨0,by omega⟩
  exact e.ne (sep high h c.2.1.symm (Corner.rotate _ geo.triangular c).1.symm)

omit [Fintype W] in
theorem SoloAt.low (sep : SoloAt G a) (high : 7 ≤ G.degree a)
    (za : G.Adj z a) (zx : G.Adj z x) (ne : a ≠ x) : G.degree x ≤ 6 :=
  le_of_not_gt fun hx => ne (sep high hx za zx)

omit [Fintype W] in
theorem SoloAt.not_joint (sep : SoloAt G a) (high : 7 ≤ G.degree a)
    (za : G.Adj z a) : ¬JointAt G z := by
  rintro ⟨_,_,ne,l,m,w,v⟩
  exact ne ((sep high m za l).symm.trans (sep high v za w))

omit [Fintype W] in
theorem low_at (free : ¬JointAt G z) (high : 7 ≤ G.degree a)
    (za : G.Adj z a) (zx : G.Adj z x) (ne : a ≠ x) : G.degree x ≤ 6 :=
  le_of_not_gt fun hx => free ⟨_,_,ne,za,high,zx,hx⟩

include geo in
theorem SeparateStars.lone (sep : SeparateStars G) (high : 7 ≤ G.degree a) : ¬Touch G a :=
  SoloAt.lone geo (fun _ _ v w => sep v w) high

omit [Fintype W] in
theorem SeparateStars.low (sep : SeparateStars G) (high : 7 ≤ G.degree a)
    (za : G.Adj z a) (zx : G.Adj z x) (ne : a ≠ x) : G.degree x ≤ 6 :=
  SoloAt.low (fun _ _ v w => sep v w) high za zx ne

structure StripSite (R : Data G) (a : W) : Prop where
  sep : SoloAt G a
  cov : Covered G
  guard : Protected G
  stop : NoCap G
  alone : ApartBare G
  bad : 7 ≤ G.degree a → ¬FitsRim R a
  across : ∀ {w} {l : Fin 6 → W}, G.degree w = 6 → RimAt R w l →
    ∀ j, G.degree (l (1+j)) = 5 → G.degree (l (2+j)) = 6 →
      G.degree (l (3+j)) = 6 → G.degree (l (4+j)) = 5 → False
  short : ∀ {k}, Plate.Chart Stair.frame R k → False
  tip : ∀ {k}, Plate.Chart Tip.frame R k → False
  turn : ∀ {k}, Plate.Chart Turn.frame R k → False

theorem StripGuards.site (h : StripGuards R) (a : W) : StripSite R a :=
  ⟨fun _ _ v w => h.sep v w,h.cov,h.guard,h.stop,h.alone,h.bad a,h.across,h.short,h.tip,h.turn⟩

end
end FourColor.Augment.Local.Straight.Surround
