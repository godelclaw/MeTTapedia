import MettapediaFourColor.FiveSixSeventeen
import MettapediaFourColor.SixteenContact

/-! On the sphere refuting universal all-five rims at sixteen, the six
at vertex one has exactly one six contact. Use it without a colour table. -/
namespace FourColor.SixteenContact

open ContactSelection
open Mettapedia.GraphTheory.FourColor
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

theorem leaf : graph.degree 1 = 6 ∧ ¬ Split graph 1 := by
  refine ⟨(sixes 1).mpr (by simp),?_⟩
  have only (v : V) (e : graph.Adj 1 v) (h : graph.degree v = 6) : v = 5 := by
    rcases (sixes v).mp h with rfl | rfl | rfl | rfl
    · exact (e.ne rfl).elim
    · rfl
    · exact absurd e (by decide +kernel)
    · exact absurd e (by decide +kernel)
  rintro ⟨y,z,ey,ez,sy,sz,ne,_⟩
  exact ne ((only y ey sy).trans (only z ez sz).symm)

theorem by_contact : graph.Colorable 4 := by
  have n : Nat.card graph.Dart = 84 := by
    have d : Nat.card graph.Dart + 12 = 6 * Fintype.card V :=
      FewEarSize.darts _ (EulerianSphere.ofSimple rotation sphere)
    rw [Fintype.card_fin] at d
    omega
  have native : NativeTwoSeamContinuation.Smaller rotation.toRotationSystem := by
    intro _ _ _ _ _ _ S core geom minimum upper remote odd low strict
    change Nat.card S.D < Nat.card graph.Dart at strict
    exact (FiveSixSeventeen.bounded (Nat.card S.D)).1 (by omega)
      S core geom minimum upper remote odd low rfl
  exact FiveSixSeventeen.at_contact rotation sphere degrees 1 leaf.1 leaf.2 native

end FourColor.SixteenContact
