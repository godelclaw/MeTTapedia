import MettapediaFourColor.MixedDiamondControlGeometry

/-!
# Actual retained edges of the compound mixed-diamond reduction

Every terminal edge lifts to one original edge with the correct two vertex
labels. The induced dart injection preserves reversal. Conversely every
original edge either contracts inside a fibre or projects to a terminal edge.
These checks concern the actual endpoint carriers, independently of colouring.
-/
namespace FourColor.MixedDiamondControlDarts
open SimpleGraph MixedDiamondControlData

theorem projected_edges : ∀ u v : Fin 27, MixedDiamondControlSource.graph.Adj u v →
    completeProjection u = completeProjection v ∨
      MixedDiamondControlTerminal.graph.Adj (completeProjection u) (completeProjection v) :=
  by decide +kernel

theorem lifted_edges : ∀ a b : Fin 10, MixedDiamondControlTerminal.graph.Adj a b →
    MixedDiamondControlSource.graph.Adj (dartLift a b) (dartLift b a) ∧
      completeProjection (dartLift a b) = a ∧ completeProjection (dartLift b a) = b :=
  by decide +kernel

theorem graph_exact : MixedDiamondControlSource.graph.map completeProjection =
    MixedDiamondControlTerminal.graph := by
  ext a b
  constructor
  · rintro ⟨different, u, v, edge, left, right⟩
    rcases projected_edges u v edge with same | kept
    · exact (different (left.symm.trans (same.trans right))).elim
    · simpa only [left, right] using kept
  · intro edge
    obtain ⟨old, left, right⟩ := lifted_edges a b edge
    exact ⟨edge.ne, dartLift a b, dartLift b a, old, left, right⟩

def dartProjection (d : MixedDiamondControlTerminal.graph.Dart) :
    MixedDiamondControlSource.graph.Dart :=
  ⟨(dartLift d.fst d.snd, dartLift d.snd d.fst), (lifted_edges d.fst d.snd d.adj).1⟩

theorem labels (d : MixedDiamondControlTerminal.graph.Dart) :
    completeProjection (dartProjection d).fst = d.fst ∧
      completeProjection (dartProjection d).snd = d.snd :=
  (lifted_edges d.fst d.snd d.adj).2

theorem injective : Function.Injective dartProjection := by
  intro a b same
  apply Dart.ext
  exact Prod.ext
    ((labels a).1.symm.trans ((congrArg (fun d => completeProjection d.fst) same).trans
      (labels b).1))
    ((labels a).2.symm.trans ((congrArg (fun d => completeProjection d.snd) same).trans
      (labels b).2))

theorem reversal (d : MixedDiamondControlTerminal.graph.Dart) :
    dartProjection d.symm = (dartProjection d).symm := by
  apply Dart.ext
  rfl

end FourColor.MixedDiamondControlDarts
