import MettapediaFourColor.OriginalLowOddAncestry
import MettapediaFourColor.SourceBoundaryColouring

/-!
# Low original-parity defects close the single-ear source frontier

The original twelve pentagons pay for all native odd vertices except
low ones. Complete injective source labels identify the actual original
vertices that pay. At twelve-odd saturation the absorbed pentagons are
therefore bounded by the number of low odd vertices.

Combining this with the proved original-region resource theorem colours
the original source when core degree plus that low count is below twelve.
In particular, a degree-eight core with one isolated three-valent vertex
is closed. No recursive colouring hypothesis is used.
-/
namespace FourColor.SourceLowOddColouring
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness EulerianSphere

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {X V E : Type} [Fintype X] [DecidableEq X]
  [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {G : SimpleGraph X} [DecidableRel G.Adj]
  (rotation : Data G) (sphere : SphericalSixStarSupply.Sphere G rotation)
  (originalDegrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6)
  (R : RotationSystem.{0, 0, 0} V E) (core : V)

def lowOdd : Finset V := Finset.univ.filter (fun v =>
  v ≠ core ∧ Odd (degree R v) ∧ degree R v ≤ 3)

variable (q : X → V) (A : OriginalLowOddAncestry.Data G R core)
  (readback : ∀ v, v ≠ core → q (A.vertex v) = v)

include sphere originalDegrees readback in
theorem count : (SourceCollapsedRegionAccount.pentagons (G := G) q core).card +
    (NativeCoreParity.oddOutside R core).card ≤ 12 + (lowOdd R core).card := by
  have cover : (NativeCoreParity.oddOutside R core).image A.vertex ⊆
      SourceParityLocalization.exteriorFives (G := G) q core ∪
        (lowOdd R core).image A.vertex := by
    intro x member
    obtain ⟨v,inside,rfl⟩ := Finset.mem_image.mp member
    obtain ⟨away,odd⟩ := (Finset.mem_filter.mp inside).2
    rcases A.odd v away odd with five | low
    · apply Finset.mem_union_left
      simp only [SourceParityLocalization.exteriorFives,Finset.mem_filter,
        Finset.mem_univ,true_and]
      exact ⟨by rwa [readback v away],five⟩
    · apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨v,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,away,odd,low⟩,rfl⟩
  have bound := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  rw [Finset.card_image_of_injective _ A.injective] at bound
  have image := Finset.card_image_le (s := lowOdd R core) (f := A.vertex)
  have partition := SourceParityLocalization.original_partition rotation sphere
    originalDegrees q core
  omega

theorem low_eq_threes
    (degrees : ∀ v, v ≠ core → degree R v = 3 ∨ degree R v = 5 ∨ degree R v = 6) :
    lowOdd R core = NativeThreeFringeSupply.threes R core := by
  ext v
  simp only [lowOdd,NativeThreeFringeSupply.threes,Finset.mem_filter,
    Finset.mem_univ,true_and]
  constructor
  · rintro ⟨away,_,low⟩
    rcases degrees v away with three | five | six
    · exact ⟨away,three⟩
    · omega
    · omega
  · rintro ⟨away,three⟩
    exact ⟨away,by rw [three]; decide,by omega⟩

omit [Fintype X] [DecidableEq X] in
theorem outside_card [Finite X] (simple : NativeSimpleCore.Simple R)
    (onto : Function.Surjective q) (single : SourceConnectedFibres.SingleCore q core) :
    degree R core ≤ Nat.card {v // q v ≠ core} := by
  let outside := QuotientRegionCounts.outsideEquiv q core
    (fun away same => SourceQuotientCounts.exterior_single q core single away same) onto
  let embed : (rotationPrimalGraph R).neighborSet core → {v // q v ≠ core} :=
    fun v => outside.symm
      ⟨v.val,(show (rotationPrimalGraph R).Adj core v.val from v.property).ne.symm⟩
  have injective : Function.Injective embed := by
    intro a b same
    have labels := outside.symm.injective same
    exact Subtype.ext (congrArg (fun v : {w : V // w ≠ core} => v.val) labels)
  have bound := Nat.card_le_card_of_injective embed injective
  have exactDegree : Nat.card ((rotationPrimalGraph R).neighborSet core) = degree R core := by
    rw [Nat.card_eq_fintype_card,SimpleGraph.card_neighborSet_eq_degree]
    exact ((rotationPrimalGraph R).degree_instance_independent core _ _).trans
      (NativeSimpleRealization.degree R simple core)
  rwa [exactDegree] at bound

variable (geometry : Geometry R) (simple : NativeSimpleCore.Simple R)
  (onto : Function.Surjective q) (observed : G.map q = rotationPrimalGraph R)
  (single : SourceConnectedFibres.SingleCore q core)
  (fibres : SourceConnectedFibres.Connected G q)
  (large : 7 ≤ Nat.card {v // q v = core})
  (opposite : 7 ≤ Nat.card {v // q v ≠ core})

include sphere originalDegrees readback geometry simple onto observed single fibres
  large opposite in
theorem colourable_of_deficit
    (full : (NativeCoreParity.oddOutside R core).card = 12)
    (deficit : degree R core + (lowOdd R core).card < 12) : G.Colorable 4 := by
  have cost := count rotation sphere originalDegrees R core q A readback
  rcases SourceCollapsedRegionAccount.colourable_or_resource rotation sphere R core geometry simple
      q onto observed single originalDegrees fibres large opposite with solved | resource
  · exact solved
  · omega

include sphere originalDegrees readback geometry simple onto observed single fibres
  large opposite in
theorem single_ear
    (degrees : ∀ v, v ≠ core → degree R v = 3 ∨ degree R v = 5 ∨ degree R v = 6)
    (full : (NativeCoreParity.oddOutside R core).card = 12)
    (one : (NativeThreeFringeSupply.threes R core).card = 1)
    (eight : degree R core = 8) : G.Colorable 4 := by
  apply colourable_of_deficit rotation sphere originalDegrees R core q A readback geometry simple
    onto observed single fibres large opposite full
  rw [low_eq_threes R core degrees,one,eight]
  decide

include sphere originalDegrees readback geometry simple onto observed single fibres large in
theorem supplied_single_ear
    (degrees : ∀ v, v ≠ core → degree R v = 3 ∨ degree R v = 5 ∨ degree R v = 6)
    (full : (NativeCoreParity.oddOutside R core).card = 12)
    (one : (NativeThreeFringeSupply.threes R core).card = 1)
    (eight : degree R core = 8) : G.Colorable 4 := by
  have enough := outside_card R core q simple onto single
  exact single_ear rotation sphere originalDegrees R core q A readback geometry simple onto
    observed single fibres large (by omega) degrees full one eight

end
end FourColor.SourceLowOddColouring
