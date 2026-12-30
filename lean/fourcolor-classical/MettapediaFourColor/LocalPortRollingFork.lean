import MettapediaFourColor.LocalPortRollingOpposed
import MettapediaFourColor.LocalPortRollingReturns

/-!
# Using a receiving corner in both directions
-/
namespace FourColor.Augment.Local.Port.Dual.Rolling
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts Moment
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

open Wheel.Parallel Wheel.Parallel.Plate
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap

variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite]
  {R : Data G} {S : W → Prop} {a b c d : W} {n : ℕ}

namespace Current

variable {i j k u v : W} {m : ℕ}

theorem double_run (geo : WheelGeometricDomain.Data R)
    (l : Turn G i a b c) (r : Turn G j a c b) (di : G.degree i = 5) (da : G.degree a = 5)
    (db : G.degree b = 6) (dc : G.degree c = 6) (t : Corner R a b c) :
    Slope.Run R i a b c j := by
  refine ⟨di,da,db,dc,?_,t,?_⟩
  · rcases geo.triangle_facial a i b l.ab.symm l.ac l.bc.symm with good|bad
    · exact good
    exact (l.ne (distinct_next R bad t)).elim
  rcases geo.triangle_facial a c j r.bc r.ac.symm r.ab with good|bad
  · exact good
  exact (r.ne (distinct_next (reflect R) (reflect_corner.mpr bad)
    (reflect_corner.mpr t))).elim

theorem short_fork (l : Turn G i a b c) (r : Turn G j a c b)
    (di : G.degree i = 5) (dj : G.degree j = 5)
    (da : G.degree a = 5) (db : G.degree b = 6) (dc : G.degree c = 6)
    (geo : WheelGeometricDomain.Data R) :
    Slope.Run R i a b c j ∨ Slope.Run R j a c b i := by
  rcases geo.triangle_facial a b c l.bc l.cd l.bd.symm with t|t
  · exact .inl (double_run geo l r di da db dc t)
  exact .inr (double_run geo r l dj da dc db t)

def Opportunity (G : SimpleGraph W) (S : W → Prop) :=
  ∃ i j, G.Adj i j ∧ S i ∧ ∀ p, Defect G i j p →
    ∃ q, Vertex.Route (erase G S) p q ∧ Vertex.Proper G q

theorem pivot (l : Slope.Run R i a b c j) (si : S i) (sa : S a) (sb : S b) (sc : S c)
    (sj : S j) (dj : G.degree j = 5) (geo : WheelGeometricDomain.Data R) : Circuit R S := by
  have side := l.ju
  have link : Slope.Link R S a j :=
    ⟨i,b,c,j,l,si,sa,sb,sc,(Corner.rotate R geo.triangular side).1,side.2.1.ne.symm,sj,dj⟩
  exact ⟨a,j,.inl link,.single (.inl ⟨⟨sj,dj⟩,⟨sa,l.middle⟩,side.2.1.symm⟩)⟩

/-- Two launches cross the same pair of hexagons in opposite
orders and approach the same side of the edge. -/
theorem fork [Finite W] (pass : Passed) (plane : Plane R) (cuts : Slope.Disks R)
    (atlas : Triple.Atlas R) (db : G.degree b = 6) (dc : G.degree c = 6)
    (l : Flag.Tail G S a b c) (r : Flag.Tail G S a c b) :
    Opportunity G S := by
  cases l with
  | first _ d => omega
  | @second i _ _ _ l di da db dc si sa sb sc =>
    cases r with
    | first e => omega
    | @second j _ _ _ r dj _ _ _ sj =>
      rcases short_fork l r di dj da db dc atlas.geo with h|h
      · exact (pivot h si sa sb sc sj dj atlas.geo).repair pass plane cuts atlas
      exact (pivot h sj sa sc sb si di atlas.geo).repair pass plane cuts atlas
    | long path => have e := path.tail.1; omega
  | long path =>
    cases r with
    | first _ e => omega
    | second _ _ e => have d := path.tail.1; omega
    | long back =>
      exact ⟨_,_,path.adjacent.1,path.tail.2.2.2.1,
        fun _ p => opposed_repair pass plane atlas path back p⟩

end Current

end
end FourColor.Augment.Local.Port.Dual.Rolling
