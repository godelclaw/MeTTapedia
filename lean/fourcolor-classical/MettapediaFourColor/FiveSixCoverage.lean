import MettapediaFourColor.FiveRimSaturation
import MettapediaFourColor.WingCoverage
import MettapediaFourColor.NativeTightSixWheelSupply

/-!
# Two overlapping covers of the residual five/six sphere

The twelve fives cover by closed stars if the all-six wheel is absent.
In the other direction, the cap argument and the all-five matched rim
force a six next to every vertex. Apply the same edge-overlap estimate
to each side. The two projections are used only for occurrence supply.
The matched-wheel consumer still takes an actual smaller colouring.
-/
namespace FourColor.FiveSixCoverage

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open SixStarCounting WingCoverage

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (rotation : Data G) (sphere : SphericalSixStarSupply.Sphere G rotation)
  (degrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6)

def sixes (G : SimpleGraph V) [DecidableRel G.Adj] := Finset.univ \ defects G

theorem mem_sixes (x : V) : x ∈ sixes G ↔ G.degree x = 6 := by
  simp [sixes,defects]

include degrees in
theorem degree_five (x : V) (hx : x ∈ defects G) : G.degree x = 5 :=
  (degrees x).resolve_right (Finset.mem_filter.mp hx).2

include sphere degrees in
theorem wings : FaceSaturation.Wings G :=
  FaceSaturation.wings rotation sphere.cyclic
    (EulerianDartGeometry.triangular _ (EulerianSphere.ofSimple _ sphere))
    (fun v => by rcases degrees v with h | h <;> omega)

include sphere degrees in
theorem five_bound (absent : ¬ AllSixStar G)
    {R : Finset V} (seeds : Seeds G (defects G) R) :
    Fintype.card V ≤ 24 + 4 * R.card := by
  have cap := seeded G (d := 2) (wings rotation sphere degrees) (degree_five degrees) seeds
  rw [SphericalSixStarSupply.defects_twelve G rotation sphere degrees] at cap
  have sub : (Finset.univ : Finset V) ⊆ region G (defects G) := SixStarCounting.cover G absent
  simpa only [Finset.card_univ] using (Finset.card_le_card sub).trans cap

include sphere degrees in
theorem connected_star (conn : (G.induce (defects G : Set V)).Connected)
    (large : 28 < Fintype.card V) : AllSixStar G := by
  obtain ⟨x,hx⟩ := Finset.card_pos.mp
    (show 0 < (defects G).card by
      rw [SphericalSixStarSupply.defects_twelve G rotation sphere degrees]
      decide)
  by_contra absent
  have bound := five_bound rotation sphere degrees absent (one_seed G conn hx)
  rw [Finset.card_singleton] at bound
  omega

include sphere degrees in
theorem paired_star (live : ∀ x ∈ defects G, ∃ y ∈ defects G, G.Adj x y)
    (large : 48 < Fintype.card V) : AllSixStar G := by
  by_contra absent
  have cap := paired G (d := 2) (wings rotation sphere degrees) (degree_five degrees) live
  rw [SphericalSixStarSupply.defects_twelve G rotation sphere degrees] at cap
  have sub : (Finset.univ : Finset V) ⊆ region G (defects G) := SixStarCounting.cover G absent
  have bound := (Finset.card_le_card sub).trans cap
  rw [Finset.card_univ] at bound
  omega

omit [DecidableEq V] in
include degrees in
theorem six_next_six (missing : ¬ OriginalMatchedWheelColouring.HasMatchedSix rotation)
    (v : V) (six : G.degree v = 6) : ∃ w, G.Adj v w ∧ G.degree w = 6 := by
  by_contra none
  obtain ⟨x,edge⟩ := (G.degree_pos_iff_exists_adj v).mp (by omega)
  let a : G.Dart := ⟨(v,x),edge⟩
  apply missing
  refine ⟨a,six,NativeTightSixWheelSupply.pairs,NativeTightSixWheelSupply.disjoint,?_⟩
  intro i
  rw [ite_eq_left (NativeTightSixWheelSupply.paired i)]
  exact (degrees _).resolve_right fun h => none ⟨_,WheelNeighborhood.adjacent rotation a i,h⟩

include sphere degrees in
theorem contact_bounds (contact : ∀ v, ∃ w, G.Adj v w ∧ G.degree w = 6) :
    16 ≤ Fintype.card V ∧
    ∀ R, Seeds G (sixes G) R → 12 ≤ 2 * (sixes G).card + 4 * R.card := by
  have sub : (Finset.univ : Finset V) ⊆ region G (sixes G) := by
    intro v _
    obtain ⟨w,e,six⟩ := contact v
    exact Finset.mem_biUnion.mpr
      ⟨w,(mem_sixes w).mpr six,(mem_star G w v).mpr (Or.inr e.symm)⟩
  have count := Finset.card_le_card sub
  rw [Finset.card_univ] at count
  have enough := Finset.card_le_univ (defects G)
  rw [SphericalSixStarSupply.defects_twelve G rotation sphere degrees] at enough
  have card : (sixes G).card = Fintype.card V - 12 := by
    rw [sixes,Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,
      SphericalSixStarSupply.defects_twelve G rotation sphere degrees]
  have deg (x) (hx : x ∈ sixes G) : G.degree x = 3 + 3 := (mem_sixes x).mp hx
  have wing := wings rotation sphere degrees
  constructor
  · have live (x) (_ : x ∈ sixes G) : ∃ y ∈ sixes G, G.Adj x y := by
      obtain ⟨w,e,six⟩ := contact x
      exact ⟨w,(mem_sixes w).mpr six,e⟩
    have cap := paired G wing deg live
    omega
  · intro R seeds
    have cap := seeded G wing deg seeds
    omega

/-- Restrictions supplied by geometry before any colour choices. -/
structure Limits (G : SimpleGraph V) [DecidableRel G.Adj] : Prop where
  lower : 16 ≤ Fintype.card V
  contact : ∀ v, ∃ w, G.Adj v w ∧ G.degree w = 6
  five : ∀ R, Seeds G (defects G) R → Fintype.card V ≤ 24 + 4 * R.card
  six : ∀ R, Seeds G (sixes G) R → 12 ≤ 2 * (sixes G).card + 4 * R.card
  clustered : (G.induce (defects G : Set V)).Connected → Fintype.card V ≤ 28
  paired : (∀ x ∈ defects G, ∃ y ∈ defects G, G.Adj x y) → Fintype.card V ≤ 48

include sphere degrees in
theorem limits (residual : OriginalMatchedWheelColouring.Residual rotation)
    (large : 12 < Fintype.card V) : Limits G := by
  obtain ⟨_,noStar,noMatch,filled⟩ := residual
  have contact (v : V) : ∃ w, G.Adj v w ∧ G.degree w = 6 := by
    rcases degrees v with five | six
    · exact FiveRimSaturation.next_six rotation sphere degrees filled large v five
    · exact six_next_six rotation degrees noMatch v six
  obtain ⟨lower,budget⟩ := contact_bounds rotation sphere degrees contact
  refine ⟨lower,contact,fun _ => five_bound rotation sphere degrees noStar,budget,?_,?_⟩
  · intro conn
    exact le_of_not_gt fun h => noStar (connected_star rotation sphere degrees conn h)
  · intro live
    exact le_of_not_gt fun h => noStar (paired_star rotation sphere degrees live h)

end
end FourColor.FiveSixCoverage
