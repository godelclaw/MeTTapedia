import MettapediaFourColor.StraightPoleRunEnds

/-!
# Two continuing sides of a pentagon supply the double exchange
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

open Port.Dual
open Fin.NatCast

def Closes (G : SimpleGraph W) [G.LocallyFinite] :=
  ∀ p, G.degree p = 5 → ¬ SeesEight G p →
    ∀ x y, G.Adj p x → G.Adj p y → Continues G x → Continues G y → x ≠ y → G.Adj x y

theorem FiveChecks.close_or_move (h : FiveChecks R) (prune : Pruned G)
    (blocked : ¬ DoubleFrom geo (· = 5)) :
    Closes G := by
  intro p dp low x y px py cx cy ne
  by_contra off
  obtain ⟨d,rfl,a,b⟩ := orient_continuations geo dp px py cx cy ne off
  obtain ⟨l,r,left,right⟩ := FiveChecks.run_ends geo h prune d dp low a b
  have num : G.degree d.fst = 0+5 := dp
  have x0 : G.degree (petal R d (-(0 : Index 0))) = 5 := a.1
  have x3 : G.degree (petal R d (-(3 : Index 0))) = 5 := b.1
  apply blocked
  refine ⟨0,d,num,x0,?_⟩
  rcases left with c|c <;> rcases right with e|e
  · refine ⟨6,runShort,1,3,1,5,runShort_span,?_,by decide +kernel,
      by decide,by decide,by decide +kernel,by decide,by decide,
      by constructor <;> decide +kernel,l,r,runShort_exchange⟩
    intro i hi
    fin_cases i <;> first | exact x0 | exact c | exact e | exact x3 | exact False.elim (hi rfl)
  · refine ⟨7,runMixed,1,3,1,6,runMixed_span,?_,by decide +kernel,
      by decide,by decide,by decide +kernel,by decide,by decide,
      by constructor <;> decide +kernel,l,r,runMixed_exchange⟩
    intro i hi
    fin_cases i <;> first | exact x0 | exact c | exact e | exact x3 | exact False.elim (hi rfl)
  · refine ⟨7,runMirror,1,3,1,6,runMirror_span,?_,by decide +kernel,
      by decide,by decide,by decide +kernel,by decide,by decide,
      by constructor <;> decide +kernel,l,r,runMirror_exchange⟩
    intro i hi
    fin_cases i <;> first | exact x0 | exact c | exact e | exact x3 | exact False.elim (hi rfl)
  · refine ⟨8,runFive,1,3,1,7,runFive_span,?_,by decide +kernel,
      by decide,by decide,by decide +kernel,by decide,by decide,
      by constructor <;> decide +kernel,l,r,runFive_exchange⟩
    intro i hi
    fin_cases i <;> first | exact x0 | exact c | exact e | exact x3 | exact False.elim (hi rfl)

theorem close_or_move (h : Guards R) (prune : Pruned G) (blocked : ¬ DoubleMove geo) :
    Closes G :=
  FiveChecks.close_or_move geo (h.checks geo) prune (fun z => blocked (z.low geo))

end
end FourColor.Augment.Local.Straight.Surround
