import MettapediaFourColor.StraightPoleLeafClaim

/-!
# The heptagon reads a bill from either direction of its rim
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

open Port.Height.Flood

attribute [local instance] Classical.propDecidable

variable {a b z t : W}

variable {c u : W}


open Port.Wheel Parallel Ternary

open Port.Dual.Moment Fin.NatCast

open EndCount

namespace LeafPay

omit [Finite W] in
theorem quiet_gap (quiet : QuietWings G) (da : G.degree a = 7)
    (dp : G.degree p = 5) (strip : Across G p a b t) (ap : G.Adj a p)
    (db : G.degree b = 7) (pb : Bump G p b) (dt : G.degree t = 5) :
    ¬Bump G p a ∧ ¬Bump G t a := by
  obtain ⟨x,px,bx,dx⟩ := pb
  obtain ⟨ab,pb,at',bt,ne⟩ := strip
  constructor
  · rintro ⟨u,pu,au,du⟩
    exact quiet.same ⟨a,b,p,t,u,x,ab,ap,pb.symm,at',bt,ne,au,pu,bx,px,da,db,dp,dt,du,dx⟩
  rintro ⟨u,tu,au,du⟩
  exact quiet.opposite ⟨a,b,t,p,u,x,ab,at',bt,ap,pb.symm,ne.symm,au,tu,bx,px,da,db,dt,dp,du,dx⟩

include geo in
theorem bill_price (quiet : QuietWings G) (da : G.degree a = 7)
    (dp : G.degree p = 5) (ap : G.Adj a p)
    (ac : G.Adj a c) (pc : G.Adj p c) (cb : c ≠ b)
    (strip : Across G p a b t) (au : G.Adj a u) (tu : G.Adj t u)
    (db : G.degree b = 7) {n : ℕ} (bill : Bill G p a b t n) (i j : Fin 3) :
    n ≤ price i j (tag G c) (tag G p) (tag G b) (tag G t) (tag G u) := by
  let _ := Fintype.ofFinite W
  have gb : tag G b = 0 := by simp [tag,db]
  have front : Bump G p a ↔ tag G c ≠ 0 := by
    rw [nonzero]
    constructor
    · rintro ⟨x,px,ax,dx⟩
      rcases two_facets geo ap ac pc strip.edge strip.near cb ax px with rfl|rfl
      · exact dx
      omega
    exact fun dc => ⟨c,pc,ac,dc⟩
  rcases bill with ⟨pa,h⟩|⟨pa,pb,rfl⟩
  · have z := busy dp pa
    have d := front.mp pa
    simp only [price,z,d,gb,show (2 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 1 by decide,↓reduceIte]
    rcases h with rfl|⟨pb,rfl⟩
    · exact le_rfl
    have dt : G.degree t ≠ 5 := fun dt =>
      (quiet_gap quiet da dp strip ap db pb dt).1 pa
    simp [tag,dt,share]
  have z := busy dp pb
  have d : tag G c = 0 := Classical.byContradiction fun h => pa (front.mpr h)
  have e : tag G t = 0 ∨ tag G u = 0 := by
    by_contra! h
    exact (quiet_gap quiet da dp strip ap db pb (nonzero.mp h.1)).2
      ⟨u,tu,au,nonzero.mp h.2⟩
  simp only [price,z,d,gb,show (2 : Fin 3) ≠ 0 by decide,
    show (2 : Fin 3) ≠ 1 by decide,↓reduceIte]
  exact le_trans (le_of_eq (by simp [rest,e] : 15 - share (tag G t) =
    rest (tag G t) (tag G u))) (le_max_right _ _)

end LeafPay

end
end FourColor.Augment.Local.Straight.Surround
