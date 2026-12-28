import MettapediaFourColor.NativeParallelCapFrame
import MettapediaFourColor.FourCycleBelow
import MettapediaFourColor.NativeSimpleCore

/-!
# Degree descent through a pair of parallel edges

As in NativeParallelFiveSixContinuation, split at a digon, normalize
both sides and align the complete colourings on the common edge.
Here each vertex in a normalized cap is charged to its own distinct
source vertex. No uniform degree assumption is needed.
-/
namespace FourColor.DegreeParallel

open SimpleGraph Equiv Equiv.Perm Hypermap Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open EulerianSphere NativeParallelCutSides NativeParallelCapGeometry
open NativeParallelCapTriangles ReferenceRotationRealization

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

def Smaller {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (R : RotationSystem.{0, 0, 0} V E) : Prop :=
  ∀ {U F : Type} [Fintype U] [DecidableEq U] [Fintype F] [DecidableEq F]
    (S : RotationSystem.{0, 0, 0} U F), Geometry S → Nat.card S.D < Nat.card R.D →
      ∀ e : U ↪ V, (∀ v, degree S v ≤ degree R (e v)) →
        (∀ x y, (rotationPrimalGraph R).Adj (e x) (e y) → (rotationPrimalGraph S).Adj x y) →
        FourCycleDescent.Fringe (rotationPrimalGraph R) e → (rotationPrimalGraph S).Colorable 4

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (a b : R.D)
  (source : R.vertOf a = R.vertOf b)
  (target : R.vertOf (R.alpha a) = R.vertOf (R.alpha b))
  (geometry : Geometry R) (side : OrbitFace R → Prop)
  (separates : NativeFaceSideRotation.Cut R side (cut R a b))
  (different : R.edgeOf a ≠ R.edgeOf b)

include source target geometry separates different in
theorem raw_colour (smaller : Smaller R) :
    (rotationPrimalGraph (NativeParallelCapGeometry.raw R a b side separates)).Colorable 4 := by
  obtain ⟨F⟩ := NativeParallelCapGeometry.form R a b source target geometry side separates different
  let : Finite F.Dart := F.finite
  let : Fintype F.Dart := Fintype.ofFinite _
  let : DecidableEq F.Dart := F.decEq
  let raw := NativeParallelCapGeometry.raw R a b side separates
  obtain ⟨point,_⟩ := F.onto (raw.vertOf (NativeParallelCapGeometry.outer R a b side separates))
  let S := NativeTriangularRealization.rotation F.toForm point
  have sphere := NativeTriangularRealization.geometry F.toForm point
  have strict : Nat.card S.D < Nat.card R.D := by
    have le : Nat.card S.D ≤ Nat.card raw.D := F.size_le
    exact le.trans_lt (NativeParallelCapGeometry.strict_darts R a b source target geometry
      side separates)
  let j := labels R a b geometry side separates F
  have colour := smaller S sphere strict ⟨j,labels_injective R a b geometry side separates F⟩
    (by
      intro v
      rw [degree_count R a b geometry side separates different F point v]
      have sub : triangles R side (j v) ⊆ R.dartsAt (j v) := by
        intro x member
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ((mem_triangles R side (j v) x).mp member).2⟩
      exact Finset.card_le_card sub)
    (fun x y => (NativeParallelCapFrame.adjacency R a b source target geometry side separates
      F point x y).mpr)
    (by
      have c := shore_split R a b source target geometry side separates
      refine FourCycleDescent.fringe_shore c.cover (c.small.trans (by decide)) c.edges ?_
      let f := NativeParallelCapGeometry.graphIso R a b source target geometry side separates
      let g := rawLabels R a b geometry side separates F
      intro x
      refine ⟨fun m => ⟨g.symm (f.symm ⟨x,m⟩),?_⟩,?_⟩
      · change (g (g.symm _)).val = _
        rw [g.apply_symm_apply]
        rfl
      rintro ⟨y,rfl⟩
      exact (f (g y)).property)
  obtain ⟨whole,_⟩ := NativeRotationFacialNormalization.reconstruct raw F
    (NativeParallelCapGeometry.cyclic R a b geometry side separates) point colour.some
  exact ⟨whole⟩

def shore_colour (smaller : Smaller R) :
    CliqueSeparatorColouring.ColouringOn (rotationPrimalGraph R)
      (NativeFaceShores.left R (boundary R a) side) (Fin 4) := by
  let iso := NativeParallelCapGeometry.graphIso R a b source target geometry side separates
  let colour := (raw_colour R a b source target geometry side separates
    different smaller).some
  exact SimpleGraph.Coloring.mk (fun v => colour (iso.symm v))
    (fun edge => colour.valid (iso.symm.map_rel_iff.mpr edge))

include source target geometry separates different in
theorem supplied (smaller : Smaller R) : (rotationPrimalGraph R).Colorable 4 := by
  let opposite : OrbitFace R → Prop := fun f => ¬ side f
  have reverse := NativeParallelCapFrame.complement_cut R a b side separates
  let left := shore_colour R a b source target geometry side separates different smaller
  let right := shore_colour R a b source target geometry opposite reverse different smaller
  have rightEq : NativeFaceShores.left R (boundary R a) opposite =
      NativeFaceShores.right R (boundary R a) side := by
    ext v
    simp only [NativeFaceShores.left,NativeFaceShores.right,opposite]
  have right' : CliqueSeparatorColouring.ColouringOn (rotationPrimalGraph R)
      (NativeFaceShores.right R (boundary R a) side) (Fin 4) := rightEq ▸ right
  obtain ⟨_,whole,_,_⟩ := CliqueSeparatorColouring.reconstruct (rotationPrimalGraph R)
    (shore_split R a b source target geometry side separates) left right'
  exact ⟨SimpleGraph.Coloring.mk (fun v => whole ⟨v,Finset.mem_univ _⟩)
    (fun edge => whole.valid edge)⟩

omit a b source target side separates different in
include geometry in
theorem simple_or_colourable (smaller : Smaller R) :
    NativeSimpleCore.Simple R ∨ (rotationPrimalGraph R).Colorable 4 := by
  by_cases simple : NativeSimpleCore.Simple R
  · exact Or.inl simple
  change ¬ ∀ a b : R.D, R.vertOf a = R.vertOf b →
    R.vertOf (R.alpha a) = R.vertOf (R.alpha b) → a = b at simple
  push Not at simple
  obtain ⟨a,b,source,target,different⟩ := simple
  have edges : R.edgeOf a ≠ R.edgeOf b := by
    intro same
    rcases R.edge_fiber_two_cases rfl same with equal | reverse
    · exact different equal
    · rw [reverse] at source
      exact R.no_self_loops b source.symm
  obtain ⟨side,separates⟩ := NativeParallelFaceCut.exists_cut R geometry a b source target edges
  exact Or.inr (supplied R a b source target geometry side separates edges smaller)

end
end FourColor.DegreeParallel
