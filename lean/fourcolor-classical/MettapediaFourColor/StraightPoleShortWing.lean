import MettapediaFourColor.StraightPoleFifthPlace
import MettapediaFourColor.LocalPortTernarySideQ
import MettapediaFourColor.LocalPortTernarySideP

/-!
# A short wing already admits a five-petal repair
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

open Port.Wheel Parallel.Ternary
variable {a b c f e : W}

def ShortWing (R : Data G) :=
  ∃ (d : G.Dart) (L : Layout 0 8), G.degree d.fst = 5 ∧
    Row.Numbered L ∧ Row.Repair L ∧
    ∀ i : Index 0, G.degree (petal R d (-i)) ≤ L.width i + 4

include geo in
theorem short_wing (d : G.degree v = 5)
    (ab : Corner R v a b) (bc : Corner R v b c) (cf : Corner R v c f)
    (fe : Corner R v f e) (da : G.degree a = 7)
    (dc : G.degree c = 5) (df : G.degree f = 5)
    (side : G.degree b = 5 ∧ G.degree e = 6 ∨ G.degree b = 6 ∧ G.degree e = 5) :
    ShortWing R := by
  let k : G.Dart := ⟨(v,a),ab.1⟩
  let u := petal R k (n := 0)
  obtain ⟨one,two,three,last,_⟩ := five_sites geo d ab bc cf
  have a0 : G.degree (u 0) = 7 := da
  have c2 : G.degree (u 2) = 5 := (congrArg (fun x => G.degree x) two).trans dc
  have f3 : G.degree (u 3) = 5 := (congrArg (fun x => G.degree x) three).trans df
  have b1 : G.degree (u 1) = G.degree b := congrArg (fun x => G.degree x) one
  have e4 : G.degree (u 4) = G.degree e :=
    congrArg (fun x => G.degree x) (Port.Wheel.Parallel.Wings.distinct_next R last fe)
  rcases side with ⟨db,de⟩|⟨db,de⟩
  · refine ⟨k,sideP,d,sideP_order,sideP_repair,?_⟩
    intro i
    fin_cases i
    · exact le_of_eq a0
    · exact le_of_eq (e4.trans de)
    · exact le_of_eq f3
    · exact le_of_eq c2
    · exact le_of_eq (b1.trans db)
  refine ⟨k,sideQ,d,sideQ_order,sideQ_repair,?_⟩
  intro i
  fin_cases i
  · exact le_of_eq a0
  · exact le_of_eq (e4.trans de)
  · exact le_of_eq f3
  · exact le_of_eq c2
  · exact le_of_eq (b1.trans db)

end
end FourColor.Augment.Local.Straight.Surround
