import MettapediaFourColor.FourCycleAtom
import MettapediaFourColor.LocalPortFloodOriginalSource

/-!
# What can remain after degree-preserving cuts
-/
namespace FourColor.FourCycleDescent

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open IntrinsicSphericalAssembly IntrinsicCliqueAtoms

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (rotation : Data G) (sphere : SphericalSixStarSupply.Sphere G rotation)

local notation "R" => rotation.toRotationSystem

omit [Fintype V] [DecidableEq V] in
theorem Below.trans {W U : Type} {H : SimpleGraph W} {J : SimpleGraph U}
    (a : Below G H) (b : Below H J) : Below G J := by
  obtain ⟨i,h⟩ := a
  obtain ⟨j,l⟩ := b
  exact ⟨j.trans i,fun x => (l x).trans (h (j x))⟩

/-- All the local conditions here are observable in the graph.
The degree of every remaining vertex is bounded by the degree
of a distinct original vertex. -/
def Core (H : SimpleGraph V) : Prop :=
  IsAtom H Finset.univ ∧ IsEmpty (cycleGraph 4 ↪g H) ∧
  (∀ v, 5 ≤ H.degree v) ∧ ∃ v, 7 ≤ H.degree v

include sphere in
theorem core_stars (ih : StarSmaller G) (no : ¬G.Colorable 4) : Core G := by
  have large : 4 < Fintype.card V := by
    by_contra! h
    exact no (SimpleGraph.Colorable.mono h G.colorable_of_fintype)
  have atom := no_cut rotation sphere ih no
  have low := minimum_four rotation sphere large atom
  have mn : ∀ v, 3 ≤ G.degree v := fun v => le_trans (by decide : 3 ≤ 4) (low v)
  have empty : IsEmpty (cycleGraph 4 ↪g G) := by
    refine ⟨fun C => no (four_cycle rotation sphere C ?_ ih)⟩
    exact fun v => (mn v).trans_eq (G.degree_instance_independent v _ _)
  have five (v : V) : 5 ≤ G.degree v := by
    have := low v
    by_contra! miss
    have size : G.degree v = 4 := by omega
    obtain ⟨a,e⟩ := (degree_pos_iff_exists_adj (G := G) (v := v)).mp (by omega)
    let d : G.Dart := ⟨(v,a),e⟩
    obtain ⟨C⟩ := induced rotation sphere d
      ((EulerianSimpleColouring.degree G rotation v).trans size) mn atom
    exact empty.false C
  refine ⟨atom,empty,five,?_⟩
  by_contra! upper
  apply no
  apply NativeFiveSixComplete.colourable rotation sphere
  intro v
  have lo := five v
  have hi := upper v
  omega

include sphere in
theorem core_edges (ih : EdgeSmaller G) (no : ¬G.Colorable 4) : Core G :=
  core_stars rotation sphere ih.with_stars no

include sphere in
theorem core (ih : Smaller G) (no : ¬G.Colorable 4) : Core G :=
  core_edges rotation sphere ih.with_edges no

end
end FourColor.FourCycleDescent
