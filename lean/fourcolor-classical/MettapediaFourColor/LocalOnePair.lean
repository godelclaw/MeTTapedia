import MettapediaFourColor.LocalMinimum
import MettapediaFourColor.LocalEuler
import Mettapedia.GraphTheory.FourColor.CubicDualInternalSixCondition

/-! # The remaining exchange for a single exposed pair -/
namespace FourColor.Augment.Local
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24TwoEdgeCutMinimality

noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- New compulsory edges and rematches must pay for deletions and
losses. Equality is useful only when fewer compulsory edges remain. -/
def Better {V : Type} (G : SimpleGraph V) [Fintype V] (p q : V → F2) :=
  Good G q ∧ (released G p q + loss G p q < released G q p + loss G q p ∨
    (released G p q + loss G p q = released G q p + loss G q p ∧
     released G q p < released G p q))

/-- The outstanding geometric implication, with no noncolourability
or optimality assumption. Only deficiency two enters. -/
def OnePair : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (data : Data G), BridgelessSphericalCubicMapData data.toRotationSystem →
    CubicDualInternallySixConnected G → 20 ≤ Fintype.card V → Geometry G →
    (∀ i j, G.Adj i j → ∃ f, Single G i j f) →
    ∀ p D, Narrow G p D → ∃ q, Better G p q

/-- A single pentagonal face and a one-zero flow on one of its edges
suffice to present a least obstruction with a single exposed pair. -/
theorem narrow_of_rim {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (data : Data G)
    (sphere : BridgelessSphericalCubicMapData data.toRotationSystem) (g : Geometry G)
    {i j k l m : V} (rim : Rim G (around data) i j k l m)
    {f : Sym2 V → Ink} (s : Single G l m f) (nt : ¬TaitColorable G) :
    ∃ p D, Narrow G p D ∧ Least G p :=
  narrow g nt (one_pair g data sphere rim s nt)

/-- The graph-level consumer. The classical minimality argument supplies
the one-zero flows separately. No compatibility between different flow
choices is presumed. -/
theorem spherical_of_onePair (h : OnePair) {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (data : Data G)
    (sphere : BridgelessSphericalCubicMapData data.toRotationSystem)
    (internal : CubicDualInternallySixConnected G) (bound : 20 ≤ Fintype.card V)
    (g : Geometry G) (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f) :
    TaitColorable G := by
  by_contra nt
  obtain ⟨i,j,k,l,m,rim⟩ := has_rim data sphere g
  obtain ⟨_,s⟩ := all l m rim.lm
  obtain ⟨p,D,n,least⟩ := narrow_of_rim data sphere g rim s nt
  obtain ⟨q,a,b⟩ := h G data sphere internal bound g all p D n
  obtain ⟨price,tie⟩ := least.block a
  exact b.elim price.not_gt fun r => (tie r.1.symm).not_gt r.2

end
end FourColor.Augment.Local
