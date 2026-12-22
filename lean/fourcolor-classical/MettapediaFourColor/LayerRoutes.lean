import MettapediaFourColor.LayerQueries
import MettapediaFourColor.HingeRoutes

/-! # Exact shared phase constraints for hinge queries

A query requests a given equality or inequality at two ports. A route
accumulates such tests on one fixed complete field. This semantics concerns
colour compatibility. Admissibility of a geometric flip is separate.
-/
namespace FourColor.Layer
open Mettapedia.GraphTheory.FourColor
open Mettapedia.GSLT Mettapedia.GSLT.Ultrainfinite
open Mettapedia.GSLT.RelationalRouteSemantics Mettapedia.GSLT.ProofRelevantPresentation
open Mettapedia.Cybernetics.DistinctionCalculus

noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

variable {V : Type} (G : SimpleGraph V) (p q : V → F2)

def queries (V : Type) : GSLT.{0} where
  Term := List (Query V)
  equations := ⟨Eq,⟨Eq.refl,Eq.symm,Eq.trans⟩⟩
  rewrites a b := Nonempty (Ask a b)
  rewrites_resp_left := by rintro a b c rfl e; exact ⟨c,e,rfl⟩
  rewrites_resp_right := by intro a b c e eq; subst c; exact e

def steps (V : Type) : StepPresentation (queries V) where
  Evidence := Ask
  erases_iff := fun _ _ => Iff.rfl

theorem exact_observer :
    Tolerance.DistortsAtMost
      (Tolerance.ofReport (accepts G p q))
      (Tolerance.ofReport (answers G p q)) id 0 := by
  intro a b
  simp [Tolerance.distance,Tolerance.ofReport,observer]

def name : Mettapedia.GraphTheory.FourColor.Color ↪ FourColor.Color :=
  (Fintype.equivOfCardEq (by decide +kernel)).toEmbedding

theorem diagonal (f : Phase G p) (x y : V) (z w : FourColor.Color)
    (ok : TriangleHinge.legal (name (paint G p q f x)) z (name (paint G p q f y)) w) :
    accepts G p q f ⟨x,y,false⟩ ↔
      TriangleHinge.turn z w (name (paint G p q f x)) =
        TriangleHinge.turn w z (name (paint G p q f y)) := by
  rw [← (TriangleHinge.switch_iff ok).2.2.2,read]
  simp

end
end FourColor.Layer
