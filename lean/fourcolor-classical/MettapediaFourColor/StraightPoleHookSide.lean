import MettapediaFourColor.StraightPoleHookTurn

/-!
# Read the row opposite a single contact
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

variable {s e : W}

include geo in
theorem hook_side_at (h : HookRule R) (cov : Covered G) (free : ¬JointAt G t)
    (high : 7 ≤ G.degree a) (hp : BareFive G p) (zp : G.Adj z p)
    (left : ¬G.Adj c p) (right : ¬G.Adj t p) (dt : G.degree t = 6)
    (prev : Corner R a c z) (step : Corner R a z t) (next : Corner R a t e) :
    G.degree e ≠ 5 := by
  have dz := bare_hex geo cov hp.1 hp.2 zp.symm
  obtain ⟨y,q,x,c',row⟩ := read_six geo dz (Corner.rotate _ geo.triangular step)
  have edge : c' = c := corner_right_unique (show Corner R z a c' from row.order 5)
    (Corner.rotate _ geo.triangular (Corner.rotate _ geo.triangular prev))
  subst c'
  have off : ¬G.Adj a p := fun l => hp.2 ⟨_,l.symm,high⟩
  have atThree : q = p := by
    obtain ⟨i,hi⟩ := row.covers zp
    have ne : a ≠ p := by have := hp.1; intro eq; rw [eq] at high; omega
    fin_cases i
    · exact (ne hi).elim
    · change t = p at hi
      exact (off (hi ▸ (row.edge geo.triangular 0 : G.Adj a t))).elim
    · change y = p at hi
      exact (right (hi ▸ (row.edge geo.triangular 1 : G.Adj t y))).elim
    · exact hi
    · change x = p at hi
      exact (left (hi ▸ (row.edge geo.triangular 4 : G.Adj x c).symm)).elim
    change c = p at hi
    exact (off (hi ▸ (row.edge geo.triangular 5 : G.Adj c a).symm)).elim
  subst q
  have dy := bare_hex geo cov hp.1 hp.2 (row.edge geo.triangular 2 : G.Adj y p).symm
  have shift : (fun i : Fin 6 => (![a,t,y,p,x,c] : Fin 6 → W) (i+3)) = ![p,x,c,a,t,y] := by
    funext i; fin_cases i <;> rfl
  have r := row.add 3
  rw [shift] at r
  exact fun de => hook_turn_free geo h free high hp r dz dy dt de step next

include geo in
theorem hook_side (h : HookRule R) (cov : Covered G) (sep : SoloAt G a)
    (high : 7 ≤ G.degree a) (hp : BareFive G p) (zp : G.Adj z p)
    (left : ¬G.Adj c p) (right : ¬G.Adj t p) (dt : G.degree t = 6)
    (prev : Corner R a c z) (step : Corner R a z t) (next : Corner R a t e) :
    G.degree e ≠ 5 :=
  hook_side_at geo h cov (sep.not_joint high step.2.1.symm) high hp zp
    left right dt prev step next

end
end FourColor.Augment.Local.Straight.Surround
