import MettapediaFourColor.TwoTipFourRecognition
import MettapediaFourColor.CycleFaceShores

/-!
# A repeated outer neighbour supplies a literal four-cycle cut

In a recognized two-tip wheel, a common extra neighbour gives a four-cycle
through the hub, induced when the tips are separated. Spherical geometry supplies
its exact face-side cut and actual vertex shores. The shores cover the
whole graph, intersect in exactly the four named vertices, and have no
edge between their exclusive interiors. No colouring or successful cap
admission is assumed. Turning these shores into admitted smaller caps is
a separate obligation.
-/
namespace FourColor.TwoTipRepeatedExtraCut

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24CubicSmallBoundaryCycle

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (N : TwoTipFourRecognition.Form G)

abbrev first := PuncturedStarReturns.rim N.rotation N.d (0 : Fin 10)
abbrev second := PuncturedStarReturns.rim N.rotation N.d
  (TwoTipFourIndices.tip N.k N.bound)
abbrev extra := MixedRimStars.extra N.rotation N.d N.sphere.cyclic N.arity
  (TwoTipFourRecognition.triangular N) (0 : Fin 10)
abbrev otherExtra := MixedRimStars.extra N.rotation N.d N.sphere.cyclic N.arity
  (TwoTipFourRecognition.triangular N) (TwoTipFourIndices.tip N.k N.bound)

theorem first_edge : G.Adj N.d.fst (first N) :=
  WheelNeighborhood.adjacent N.rotation N.d (0 : Fin 10)

theorem second_edge : G.Adj N.d.fst (second N) :=
  WheelNeighborhood.adjacent N.rotation N.d (TwoTipFourIndices.tip N.k N.bound)

theorem extra_edge : G.Adj (first N) (extra N) :=
  (MixedRimStars.six_left N.rotation N.d N.sphere.cyclic N.arity
    (TwoTipFourRecognition.triangular N) (0 : Fin 10)).2.1

theorem other_extra_edge : G.Adj (second N) (otherExtra N) :=
  (MixedRimStars.six_left N.rotation N.d N.sphere.cyclic N.arity
    (TwoTipFourRecognition.triangular N) (TwoTipFourIndices.tip N.k N.bound)).2.1

theorem tips_distinct : first N ≠ second N := by
  intro same
  have indices := WheelNeighborhood.neighbor_injective N.rotation N.d N.sphere.cyclic
    N.arity (by decide : 0 < 10) same
  have values := congrArg Fin.val indices
  change 0 = 2 * N.k + 1 at values
  omega

theorem extra_ne_hub : extra N ≠ N.d.fst :=
  MixedRimStars.extra_ne_hub N.rotation N.d N.sphere.cyclic N.arity
    (TwoTipFourRecognition.triangular N) 0 N.first_six

theorem hub_extra_not_adjacent : ¬ G.Adj N.d.fst (extra N) := by
  intro edge
  obtain ⟨i,same⟩ := WheelNeighborhood.covers N.rotation N.d N.sphere.cyclic N.arity edge
  exact MixedRimStars.extra_ne_rim N.rotation N.d N.sphere.cyclic N.arity
    (TwoTipFourRecognition.triangular N) N.chordless 0 i N.first_six same.symm

theorem tips_not_adjacent (positive : 1 ≤ N.k) (proper : N.k ≤ 3) :
    ¬ G.Adj (first N) (second N) := by
  intro edge
  rcases N.chordless 0 (TwoTipFourIndices.tip N.k N.bound) edge with before | after
  · have values := congrArg Fin.val before
    change 2 * N.k + 1 = 9 at values
    omega
  · have values := congrArg Fin.val after
    change 2 * N.k + 1 = 1 at values
    omega

def walk (shared : extra N = otherExtra N) : G.Walk N.d.fst N.d.fst :=
  .cons (first_edge N) (.cons (extra_edge N)
    (.cons (shared.symm ▸ (other_extra_edge N).symm) (.cons (second_edge N).symm .nil)))

theorem walk_cycle (shared : extra N = otherExtra N) : (walk N shared).IsCycle := by
  have ab := (first_edge N).ne
  have bc := (extra_edge N).ne
  have ce : extra N ≠ second N := (shared.symm ▸ (other_extra_edge N).ne).symm
  have ea := (second_edge N).ne.symm
  have ac := (extra_ne_hub N).symm
  have be := tips_distinct N
  simp [walk,SimpleGraph.Walk.isCycle_def,SimpleGraph.Walk.isTrail_def,
    ab,bc,ce,ea,ac,be,Ne.symm ab,Ne.symm ea,Ne.symm ac]

theorem rim (shared : extra N = otherExtra N) :
    CycleFaceShores.rim (walk N shared) = {N.d.fst,first N,extra N,second N} := by
  ext v
  simp [CycleFaceShores.rim,walk,or_assoc,or_left_comm,or_comm]

theorem supplied (shared : extra N = otherExtra N) :
    ∃ side : OrbitFace N.rotation.toRotationSystem → Prop,
      (crossingEdgeFinset (NativeTriangularDual.graph N.rotation N.sphere) side).card = 4 ∧
      (∀ d : G.Dart, d.edge ∈ (walk N shared).edges ↔
        (side (dartOrbitFace N.rotation.toRotationSystem d) ∧
          ¬ side (dartOrbitFace N.rotation.toRotationSystem d.symm)) ∨
        (side (dartOrbitFace N.rotation.toRotationSystem d.symm) ∧
          ¬ side (dartOrbitFace N.rotation.toRotationSystem d))) ∧
      Nonempty {f // side f} ∧ Nonempty {f // ¬ side f} ∧
      CycleFaceShores.left N.rotation (walk N shared) side ∪
        CycleFaceShores.right N.rotation (walk N shared) side = Finset.univ ∧
      CycleFaceShores.left N.rotation (walk N shared) side ∩
        CycleFaceShores.right N.rotation (walk N shared) side =
          {N.d.fst,first N,extra N,second N} ∧
      (∀ u v, u ∈ CycleFaceShores.left N.rotation (walk N shared) side →
        u ∉ CycleFaceShores.right N.rotation (walk N shared) side →
        v ∈ CycleFaceShores.right N.rotation (walk N shared) side →
        v ∉ CycleFaceShores.left N.rotation (walk N shared) side → ¬ G.Adj u v) := by
  have low : ∀ v, 3 ≤ G.degree v := by
    intro v
    by_cases atCore : v = N.d.fst
    · rw [atCore,N.arity]
      decide
    · rcases N.profile v atCore with five | six <;> omega
  obtain ⟨side,width,separates,inside,outside⟩ :=
    NativeSphericalCycleCut.exists_cut N.rotation N.sphere low (walk N shared)
      (walk_cycle N shared)
  refine ⟨side,width,separates,inside,outside,
    CycleFaceShores.cover N.rotation N.sphere _ side,?_,?_⟩
  · rw [CycleFaceShores.intersection N.rotation N.sphere _ side separates,rim]
  · intro u v ul ur vr vl
    exact CycleFaceShores.no_cross N.rotation N.sphere _ side separates ul ur vr vl

end
end FourColor.TwoTipRepeatedExtraCut
