import MettapediaFourColor.LocalPortSpreadCount

/-!
# Every perfect matching misses four of six marks on one side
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

variable {a : F2}

def Pole (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → F2) (a : F2) :=
  ∀ d ∈ marked G (req G p), p d.fst = a

theorem Pole.count (b : Pole G p a) (sub : M ≤ G)
    (degree : ∀ i, (M.neighborFinset i).card = n) :
    ((meet G M p).card : ℤ) = n * ∑ i, weight p a i := by
  rw [← regular p a sub degree]
  have z : ∑ d ∈ meet G M p, weight p a d.fst = ∑ _ ∈ meet G M p, (1 : ℤ) :=
    Finset.sum_congr rfl fun d t => ite_eq_left (b _ (Finset.mem_filter.mp t).1)
  simp [z]

theorem Pole.mass (b : Pole G p a) (h : Good G p) (geo : Geometry G) :
    2 * (size (req G p) : ℤ) = 3 * ∑ i, weight p a i := by
  have t := b.count (M := G) (n := 3) le_rfl
    (fun i => (card_neighborFinset_eq_degree G i).trans
      ((degree_instance_independent i _ _).trans (geo.cubic i)))
  have eq : meet G G p = marked G (req G p) :=
    by
      ext d
      simp only [meet,Finset.mem_filter,and_iff_left d.adj]
  rw [eq,Fence.twice h] at t
  push_cast at t
  exact t

theorem Pole.misses (b : Pole G p a) (h : Good G p) (geo : Geometry G) (m : Full G M) :
    3 * (missed G M p).card = 4 * size (req G p) := by
  have t := b.count (n := 1) m.sub (by
    intro i
    obtain ⟨j,e⟩ := m.hit i
    rw [Finset.card_eq_one]
    refine ⟨j,?_⟩
    ext k
    rw [mem_neighborFinset,Finset.mem_singleton]
    exact ⟨fun z => m.unique z e,fun z => z.symm ▸ e⟩)
  have l := Finset.card_filter_add_card_filter_not (s := marked G (req G p))
    fun d => M.Adj d.fst d.snd
  change (meet G M p).card + (missed G M p).card = _ at l
  rw [Fence.twice h] at l
  have := b.mass h geo
  omega

include sphere g in
theorem cost (b : Pole G p a) (pair : Good G p) (geo : Paired D (req G p))
    (far : Apart D p n) (s : State G M q) (m : Full G M) :
    6 + 8*n ≤ size (req G q) := by
  have z := geo.six sphere pair
  have t := b.misses pair g m
  have e : (missed G M p).card = 8 := by omega
  have l := lower sphere g pair far s m
  rw [e] at l
  omega

end Spread

end
end FourColor.Augment.Local.Port.Height
