import MettapediaFourColor.LocalPortTileGeometry
import MettapediaFourColor.LocalPortTileRead
import MettapediaFourColor.LocalPortTileMatch

/-!
# Reading the incidence bound on the actual wheel

Keep the dart giving the initial position. If the single overlap
occurs elsewhere we may start at it instead. Both flanks have
degree six independently of the starting dart.
-/
namespace FourColor.Augment.Local.Port.Wheel
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
open FourColor.Augment.Local.Port.Dual RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

namespace Tile
variable {n : ℕ} {V : Type} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite] {R : Data G}
open Budget


variable (geo : WheelGeometricDomain.Data R) (d : G.Dart) (deg : G.degree d.fst = n + 5)

abbrev degrees (R : Data G) (d : G.Dart) (i : Index n) : ℕ := G.degree (petal R d i)

omit [Fintype V] in
include geo deg in
theorem sum_spokes [Finite V] (f : V → ℕ) :
    (∑ i : Index n, f (petal R d i)) = ∑ v ∈ G.neighborFinset d.fst, f v := by
  refine Finset.sum_bij (fun i _ => petal R d i) ?_ ?_ ?_ (fun _ _ => rfl)
  · exact fun i _ => (G.mem_neighborFinset _ _).mpr (petal_adjacent R d i)
  · exact fun _ _ _ _ e => petal_injective R d geo.cyclic deg e
  intro v hv
  obtain ⟨i,hi⟩ := WheelNeighborhood.covers R d geo.cyclic deg
    ((G.mem_neighborFinset _ _).mp hv)
  exact ⟨i,Finset.mem_univ _,hi⟩

theorem read (high : 7 ≤ G.degree d.fst) (need : Middle G d.fst) :
    let p := degrees (n := n) R d
    let w := fun i : Index n => fee G d.fst (petal R d i)
    Tiling p (mark G (petal R d) (Fan.before geo d deg)) w ∧
      2 * (∑ i, c p i) + (∑ i, w i) = Budget.score G d.fst := by
  have b := Fan.read geo d deg
  refine ⟨⟨fun i => geo.minimum_degree _,?_,cover geo d deg need,pay geo d deg high,?_⟩,?_⟩
  · intro i h
    unfold mark at h
    split at h
    · rename_i e
      exact ⟨e.1,e.2.1⟩
    exact False.elim (h rfl)
  · intro i h e
    rcases e with l|r
    · have a := (b.next (i-1)).symm
      rw [sub_add_cancel] at a
      exact fee_one G h (b.spoke i).symm high a l (b.spoke _).ne
    exact fee_one G h (b.spoke i).symm high (b.next i) r (b.spoke _).ne
  let f := fun v => if G.degree v = 5 then 0 else 1
  have eq : (∑ i : Index n, c (degrees R d) i) = other G d.fst := by
    change (∑ i : Index n, f (petal R d i)) = _
    rw [sum_spokes geo d deg f,Budget.row,Finset.card_filter]
    simp only [f,ite_not]
  rw [eq,sum_spokes geo d deg (fee G d.fst)]
  rfl

theorem read_cheap (high : 7 ≤ G.degree d.fst) (need : Middle G d.fst)
    (cheap : Budget.score G d.fst ≤ 11) :
    Cover (degrees R d) (mark G (petal R d) (Fan.before geo d deg))
      (fun i => fee G d.fst (petal R d i)) := by
  obtain ⟨b,e⟩ := read geo d deg high need
  exact ⟨b,e.le.trans cheap⟩

include geo deg in
theorem orient {m : ℕ} (high : 7 ≤ G.degree d.fst) (need : Middle G d.fst)
    (cheap : Budget.score G d.fst ≤ 2 * m + 1)
    (big : 3 * m ≤ n + 6) (odd : m % 2 = 1)
    (sides : ∀ z, G.Adj d.snd z → G.Adj d.fst z → G.degree z = 6) :
    Ribbon.Profile (widths (degrees (n := n) R d)) (∑ i : Index n, widths (degrees R d) i) := by
  obtain ⟨b,e⟩ := read geo d deg high need
  have f := Fan.read geo d deg
  have at0 : petal R d (0 : Index n) = d.snd := by
    change (WheelNeighborhood.around R d 0).snd = _
    rw [WheelNeighborhood.around,pow_zero]
    rfl
  have l : degrees R d ((0 : Index n)-1) = 6 := by
    apply sides _ _ (f.spoke _)
    have a := (f.next (0-1)).symm
    rw [sub_add_cancel,at0] at a
    exact a
  have r : degrees R d ((0 : Index n)+1) = 6 := by
    apply sides _ _ (f.spoke _)
    exact at0 ▸ f.next 0
  apply ribbon b ⟨big,e.le.trans cheap⟩ odd
  simp only [mult,c,l,r,show (6 : ℕ) ≠ 5 by decide,↓reduceIte]
  omega

end Tile
end
end FourColor.Augment.Local.Port.Wheel
