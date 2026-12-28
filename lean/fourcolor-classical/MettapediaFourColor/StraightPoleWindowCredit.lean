import MettapediaFourColor.StraightPoleDoubleClaim

/-!
# A directed payment for two adjacent rim intervals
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

open Port.Dual.Moment Fin.NatCast

namespace Incidence

variable (h : StripRules R)
include geo h

/-- Count a shared pentagon after a large site on the outgoing side.
The very same edge contributes on the incoming side of the next window. -/
theorem window (high : 7 ≤ G.degree a) (l : Corner R a z t)
    (r : Corner R a t u) (ne : z ≠ u)
    (space : LastSite G z t → LastSite G t u → False) :
    claim G z + claim G u + stamp G z t + stamp G t u + extra G t + carry G z t ≤
      1 + claim G t + charge G a t + carry G t u := by
  have bucket : claim G z + stamp G z t + stamp G t u ≤ 1 := by
    unfold claim stamp
    by_cases v : LastSite G t u
    · simp [v,show ¬LastSite G z t from fun w => space w v,before_last geo h.toLastRules high l r v]
    by_cases e : LastSite G z t
    · obtain ⟨p,hp,zp,off⟩ := e
      simp [v,show LastSite G z t from ⟨p,hp,zp,off⟩,
        bare_hex geo h.cov hp.1 hp.2 zp.symm]
    simp only [v,e,ite_false,add_zero]
    split <;> decide
  have hand : extra G t + carry G z t ≤ claim G t := by
    unfold extra carry claim
    by_cases p : privateFive G t
    · have small : G.degree z ≤ 6 :=
        low_at p.2 high r.1.symm (Corner.rotate _ geo.triangular l).1.symm l.1.ne
      simp [p,p.1,show ¬7 ≤ G.degree z by omega]
    simp only [p,ite_false,zero_add]
    split_ifs <;> omega
  by_cases f : G.degree u = 5
  · have right : claim G u = 1 := ite_eq_left f
    by_cases b : G.degree z = 5 ∨ LastSite G z t ∨ LastSite G t u
    · by_cases large : 7 ≤ G.degree t
      · have : carry G t u = 1 := ite_eq_left ⟨large,f⟩
        omega
      have j := double_claim geo h high l r ne (by omega) b f
      have tMin := geo.minimum_degree t
      by_cases d : G.degree t = 6
      · have : charge G a t = 1 := ite_eq_left ⟨d,j,_,r.2.1,(Corner.rotate _ geo.triangular r).1,f⟩
        omega
      have small : G.degree z ≤ 6 := by
        rcases b with five|⟨p,hp,zp,_⟩|⟨p,hp,tp,_⟩
        · omega
        · exact le_of_eq (bare_hex geo h.cov hp.1 hp.2 zp.symm)
        · exact (d (bare_hex geo h.cov hp.1 hp.2 tp.symm)).elim
      have : claim G t = 1 := ite_eq_left (by omega)
      have : carry G z t = 0 := ite_eq_right fun k => by have := k.1; omega
      have : extra G t = 0 := ite_eq_right fun k => k.2 j
      omega
    push Not at b
    have : claim G z = 0 := ite_eq_right b.1
    have : stamp G z t = 0 := ite_eq_right b.2.1
    have : stamp G t u = 0 := ite_eq_right b.2.2
    omega
  have : claim G u = 0 := ite_eq_right f
  omega

end Incidence

end
end FourColor.Augment.Local.Straight.Surround
