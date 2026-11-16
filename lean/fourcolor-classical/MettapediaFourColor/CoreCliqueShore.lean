import MettapediaFourColor.CoreFringeCurvature
import MettapediaFourColor.IntrinsicSphericalAssembly

/-!
# The remote-curvature domain survives a clique cut through the core

Every seam vertex other than the core is adjacent to it. A remote shore
vertex is therefore exclusive to that shore and keeps every original
neighbour. Both remote minimum degree and the remote-five budget pass to
the actual induced smaller maps, independently of colouring witnesses.
-/
namespace FourColor.CoreCliqueShore

open SimpleGraph Mettapedia.GraphTheory.FourColor
open CliqueSeparatorColouring

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
  {left right : Finset V} (split : Split G Finset.univ left right) (core : V)
  (member : core ∈ left ∩ right)
  (near : ∀ v ∈ left ∩ right, v ≠ core → G.Adj core v)

local notation "H" => G.induce (left : Set V)

def coreVertex {s : Finset V} (inside : core ∈ s) : ↥(s : Set V) := ⟨core,inside⟩

local notation "c" => coreVertex core (And.left (Finset.mem_inter.mp member))

omit [Fintype V] in
include near in
theorem remote_origin (v : ↥(left : Set V)) (away : v ≠ c) (remote : ¬ (H).Adj c v) :
    v.val ≠ core ∧ ¬ G.Adj core v.val ∧ v.val ∉ right := by
  have different : v.val ≠ core := fun same => away (Subtype.ext same)
  have notAdjacent : ¬ G.Adj core v.val := remote
  refine ⟨different,notAdjacent,?_⟩
  intro other
  exact notAdjacent (near v.val (Finset.mem_inter.mpr ⟨v.property,other⟩) different)

def neighbourEquiv (v : ↥(left : Set V)) (exclusive : v.val ∉ right) :
    (H).neighborSet v ≃ G.neighborSet v.val where
  toFun w := ⟨w.val.val,w.property⟩
  invFun w := ⟨⟨w.val,SphericalCliqueSeparators.neighbour_stays G split
    v.property exclusive w.property⟩,w.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

include split in
theorem degree (v : ↥(left : Set V)) (exclusive : v.val ∉ right) :
    (H).degree v = G.degree v.val := by
  rw [← SimpleGraph.card_neighborSet_eq_degree,← SimpleGraph.card_neighborSet_eq_degree]
  exact Fintype.card_congr (neighbourEquiv G split v exclusive)

include split near in
theorem remote_minimum
    (lower : ∀ v, v ≠ core → ¬ G.Adj core v → 5 ≤ G.degree v) :
    ∀ v, v ≠ c → ¬ (H).Adj c v → 5 ≤ (H).degree v := by
  intro v away remote
  obtain ⟨different,notAdjacent,exclusive⟩ := remote_origin G core member near v away remote
  rw [degree G split v exclusive]
  exact lower v.val different notAdjacent

include split near in
theorem remote_fives : (CoreFringeCurvature.remoteFive H c).card ≤
    (CoreFringeCurvature.remoteFive G core).card := by
  apply Finset.card_le_card_of_injOn Subtype.val
  · intro v hv
    obtain ⟨away,remote,five⟩ := (Finset.mem_filter.mp hv).2
    obtain ⟨different,notAdjacent,exclusive⟩ := remote_origin G core member near v away remote
    have count := degree G split v exclusive
    rw [five] at count
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,different,notAdjacent,count.symm⟩
  · intro a _ b _ same
    exact Subtype.ext same

end
end FourColor.CoreCliqueShore
