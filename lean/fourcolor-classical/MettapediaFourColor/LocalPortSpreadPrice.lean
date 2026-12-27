import MettapediaFourColor.LocalPortSpreadLayers

/-!
# Count the required darts in disjoint regions
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Spread
open Fence FourColor.Augment.Local.Port.Dual
open Dual.Moment.Chamber.LowFaces Dual.Moment.Chamber.SideBit
open SimpleGraphDartRotation GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24BridgelessFaceTwoSided
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {G M : SimpleGraph V} [DecidableRel G.Adj]
  {D : Data G} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem) (g : Geometry G)
  {p q : V → F2} {m d e : G.Dart} {n i j : ℕ} {u v : Face D}
  {A : Face D → Prop}

def missed (G M : SimpleGraph V) [DecidableRel G.Adj] (p : V → F2) :=
  (marked G (req G p)).filter fun d => ¬M.Adj d.fst d.snd

omit [DecidableEq V] in
theorem price (G M : SimpleGraph V) [DecidableRel G.Adj] (p : V → F2) (n : ℕ) :
    (∑ d ∈ marked G (req G p), (2 * radius M n d + 1)) =
      2 * n * (missed G M p).card + (marked G (req G p)).card := by
  have t (d : G.Dart) : 2 * radius M n d =
      if ¬M.Adj d.fst d.snd then 2*n else 0 := by
    unfold radius
    split_ifs <;> simp_all
  simp only [Finset.sum_add_distrib,t]
  rw [← Finset.sum_filter,Finset.sum_const,Finset.sum_const,smul_eq_mul,smul_eq_mul,
    mul_one,mul_comm _ (2*n)]
  rfl

include sphere in
theorem pack (far : Apart D p n) (mir : Junction.Mirrors D A M)
    (s : State G M q) :
    2 * n * (missed G M p).card + (marked G (req G p)).card ≤
    (marked G (req G q)).card := by
  let W := marked G (req G p)
  let B := fun d : G.Dart => bunch D q A d (radius M n d)
  have sub : W.biUnion B ⊆ marked G (req G q) := by
    intro t h
    obtain ⟨d,_,e⟩ := Finset.mem_biUnion.mp h
    exact (Finset.mem_filter.mp e).1
  have dis : (W : Set G.Dart).PairwiseDisjoint B := by
    intro d a e b ne
    refine Finset.disjoint_left.mpr fun t x y => ne ?_
    exact exclusive sphere far mir a b le_rfl le_rfl
      (Finset.mem_filter.mp x).2 (Finset.mem_filter.mp y).2
  rw [← price]
  have z := Finset.card_le_card sub
  rw [Finset.card_biUnion dis] at z
  exact le_trans (Finset.sum_le_sum fun d a => load sphere far mir a s le_rfl) z

include sphere g in
theorem lower (h : Good G p) (far : Apart D p n)
    (s : State G M q) (m : Full G M) :
    size (req G p) + n * (missed G M p).card ≤ size (req G q) := by
  obtain ⟨A,b⟩ := Junction.palettes sphere g m
  have k := pack sphere far b s
  rw [Fence.twice h,Fence.twice (good s),mul_assoc] at k
  omega

end Spread

end
end FourColor.Augment.Local.Port.Height
