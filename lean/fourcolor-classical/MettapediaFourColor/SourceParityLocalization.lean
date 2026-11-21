import MettapediaFourColor.SourceCollapsedRegionAccount
import MettapediaFourColor.SourceDegreeFibre

/-!
# Absorbed original pentagons require odd boundary vertices

A singleton exterior fibre with no core edge has its complete original
neighbourhood. Consequently every remote native odd vertex comes from an
original pentagon. The twelve original pentagons then bound the absorbed
ones by the native odd boundary when the native odd budget is saturated.
-/
namespace FourColor.SourceRemoteDegree

open SimpleGraph
noncomputable section
variable {X V : Type*} (G : SimpleGraph X) (q : X → V) (core : V)
  (single : SourceConnectedFibres.SingleCore q core) (u : X) (away : q u ≠ core)
  [Fintype V] [G.LocallyFinite]

include single away in
theorem preserved (remote : ¬ (G.map q).Adj (q u) core) :
    (G.map q).degree (q u) = G.degree u := by
  have injective : Function.Injective (SourceDegreeFibre.neighbours G q core single u away) := by
    intro a b same
    have labels : q a.val = q b.val := congrArg Subtype.val same
    rcases single a.val b.val labels with equal | atCore
    · exact Subtype.ext equal
    · have edge := (SourceDegreeFibre.neighbours G q core single u away a).property
      change (G.map q).Adj (q u) (q a.val) at edge
      exact (remote (atCore ▸ edge)).elim
  let e := Equiv.ofBijective (SourceDegreeFibre.neighbours G q core single u away)
    ⟨injective,SourceDegreeFibre.onto G q core single u away⟩
  simpa only [card_neighborSet_eq_degree] using (Fintype.card_congr e).symm

end
end FourColor.SourceRemoteDegree

namespace FourColor.SourceParityLocalization

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness EulerianSphere

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {X V : Type} [Fintype X] [DecidableEq X]
  {G : SimpleGraph X} [DecidableRel G.Adj] (rotation : Data G)
  (sphere : SphericalSixStarSupply.Sphere G rotation)
  (degrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6)

def exteriorFives (q : X → V) (core : V) : Finset X :=
  Finset.univ.filter (fun v => q v ≠ core ∧ G.degree v = 5)

include sphere degrees in
theorem original_partition (q : X → V) (core : V) :
    (SourceCollapsedRegionAccount.pentagons (G := G) q core).card +
      (exteriorFives (G := G) q core).card = 12 := by
  let all := Finset.univ.filter (fun v => G.degree v = 5)
  have exactly : all = SixStarCounting.defects G := by
    ext v
    rcases degrees v with five | six
    · simp [all,SixStarCounting.defects,five]
    · simp [all,SixStarCounting.defects,six]
  have disjoint : Disjoint (SourceCollapsedRegionAccount.pentagons (G := G) q core)
      (exteriorFives (G := G) q core) := by
    apply Finset.disjoint_left.mpr
    intro v left right
    exact (Finset.mem_filter.mp right).2.1 (Finset.mem_filter.mp left).2.1
  have cover : SourceCollapsedRegionAccount.pentagons (G := G) q core ∪
      exteriorFives (G := G) q core = all := by
    ext v
    simp only [SourceCollapsedRegionAccount.pentagons,exteriorFives,all,
      Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and]
    tauto
  have count := SphericalSixStarSupply.defects_twelve G rotation sphere degrees
  rw [← exactly,← cover,Finset.card_union_of_disjoint disjoint] at count
  exact count

variable {E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (core : V)
  (simple : NativeSimpleCore.Simple R) (q : X → V)
  (onto : Function.Surjective q) (observed : G.map q = rotationPrimalGraph R)
  (single : SourceConnectedFibres.SingleCore q core)

def boundaryOdd : Finset V := Finset.univ.filter (fun v =>
  v ≠ core ∧ (rotationPrimalGraph R).Adj core v ∧ Odd (degree R v))

omit [DecidableEq X] in
include simple observed single in
theorem remote_degree (u : X) (away : q u ≠ core)
    (remote : ¬ (rotationPrimalGraph R).Adj core (q u)) : degree R (q u) = G.degree u := by
  have absence : ¬ (G.map q).Adj (q u) core := by
    rw [observed]
    exact fun edge => remote edge.symm
  have original := SourceRemoteDegree.preserved G q core single u away absence
  rw [observed] at original
  exact (NativeSimpleRealization.degree R simple (q u)).symm.trans
    ((SimpleGraph.degree_instance_independent (q u) _ _).trans original)

include sphere degrees simple onto observed single in
theorem bound : (SourceCollapsedRegionAccount.pentagons (G := G) q core).card +
    (NativeCoreParity.oddOutside R core).card ≤ 12 + (boundaryOdd R core).card := by
  have cover : NativeCoreParity.oddOutside R core ⊆
      (exteriorFives (G := G) q core).image q ∪ boundaryOdd R core := by
    intro v member
    obtain ⟨away,odd⟩ := (Finset.mem_filter.mp member).2
    by_cases near : (rotationPrimalGraph R).Adj core v
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,away,near,odd⟩)
    · obtain ⟨u,atVertex⟩ := onto v
      have original := remote_degree R core simple q observed single u (atVertex ▸ away)
        (atVertex ▸ near)
      have five : G.degree u = 5 := by
        rcases degrees u with five | six
        · exact five
        · rw [atVertex,six] at original
          rw [original] at odd
          exact (by decide : ¬ Odd 6) odd |>.elim
      apply Finset.mem_union_left
      have member : u ∈ exteriorFives (G := G) q core := by
        simp only [exteriorFives,Finset.mem_filter,Finset.mem_univ,true_and]
        exact ⟨atVertex ▸ away,five⟩
      exact Finset.mem_image.mpr ⟨u,member,atVertex⟩
  have count := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  have image := Finset.card_image_le (s := exteriorFives (G := G) q core) (f := q)
  have original := original_partition rotation sphere degrees q core
  omega

include sphere degrees simple onto observed single in
theorem saturated (full : (NativeCoreParity.oddOutside R core).card = 12) :
    (SourceCollapsedRegionAccount.pentagons (G := G) q core).card ≤
      (boundaryOdd R core).card := by
  have total := bound rotation sphere degrees R core simple q onto observed single
  omega

end
end FourColor.SourceParityLocalization
