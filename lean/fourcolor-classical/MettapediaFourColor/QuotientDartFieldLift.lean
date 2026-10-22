import MettapediaFourColor.QuotientDartColoring

/-! A complete simple quotient field supplies actual colours on every retained dart. -/

namespace FourColor.QuotientDartFieldLift

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation ExceptionalOverlap

noncomputable section

variable {V W : Type*} {G : SimpleGraph V} (R : Data G) (tri : Triangular R) (q : V → W)

def value (C : (G.map q).Coloring Color) :
    {d : G.Dart // QuotientDartGeometry.keep q d} → Color := fun d => C (q d.val.fst)

theorem proper (C : (G.map q).Coloring Color) :
    (QuotientDartGeometry.carrier R tri q).GraphColoring (value q C) := by
  constructor
  · intro d
    change C (q d.val.snd) ≠ C (q d.val.fst)
    exact (C.valid (SimpleGraph.map_adj_apply' d.val.adj d.property)).symm
  · intro d
    exact congrArg C (QuotientDartGeometry.label_node R tri q d)

theorem through_iso {U : Type*} {H : SimpleGraph U} (E : G.map q ≃g H) (p : V → U)
    (observation : ∀ v, E (q v) = p v) (C : H.Coloring Color) :
    (QuotientDartGeometry.carrier R tri q).GraphColoring (fun d => C (p d.val.fst)) := by
  let k := value q (C.comp E.toHom)
  have same : k = (fun d => C (p d.val.fst)) := by
    funext d
    exact congrArg C (observation d.val.fst)
  rw [← same]
  exact proper R tri q (C.comp E.toHom)

end
end FourColor.QuotientDartFieldLift
