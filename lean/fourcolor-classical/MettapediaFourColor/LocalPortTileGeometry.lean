import MettapediaFourColor.LocalPortTileSelect
import MettapediaFourColor.LocalPortTileRim

/-!
# From pentagonal neighbourhoods to a covered rim

A five between two fives needs a second high neighbour. It is
outside the wheel, hence is the seam across one of the two
incident rim edges. Charge both ends of each such edge.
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


def mark (G : SimpleGraph V) [G.LocallyFinite] (P Y : Index n → V) (i : Index n) : ℕ :=
  if G.degree (P i) = 5 ∧ G.degree (P (i + 1)) = 5 ∧ 7 ≤ G.degree (Y (i + 1))
  then 1 else 0

def Middle (G : SimpleGraph V) [G.LocallyFinite] (y : V) :=
  ∀ x, G.degree x = 5 → G.Adj x y → flanked G y x →
    ∃ z, G.Adj x z ∧ z ≠ y ∧ 7 ≤ G.degree z

variable (geo : WheelGeometricDomain.Data R) (d : G.Dart) (deg : G.degree d.fst = n + 5)

omit [Fintype V] in
include geo deg in
theorem neighbours [Finite V] (i : Index n) (a : ℕ) (l : G.degree (petal R d (i - 1)) = a)
    (r : G.degree (petal R d (i + 1)) = a) :
    ∀ z, G.Adj (petal R d i) z → G.Adj d.fst z → G.degree z = a := by
  intro z xz yz
  obtain ⟨j,rfl⟩ := WheelNeighborhood.covers R d geo.cyclic deg yz
  rcases (petal_edge_iff R d geo.cyclic deg geo.triangular geo.triangle_facial i j).mp xz
    with e|e
  · exact e.symm ▸ r
  exact (eq_sub_iff_add_eq.mpr e.symm : j = i - 1).symm ▸ l

omit [Fintype V] in
theorem cover [Finite V] (need : Middle G d.fst) (i : Index n) :
    1 ≤ mult (fun j => G.degree (petal R d j)) (mark G (petal R d) (Fan.before geo d deg)) i := by
  have f := Fan.read geo d deg
  unfold mult mark
  rw [sub_add_cancel]
  simp only [c]
  by_cases l : G.degree (petal R d (i - 1)) = 5
  · by_cases s : G.degree (petal R d i) = 5
    · by_cases r : G.degree (petal R d (i + 1)) = 5
      · have both : flanked G d.fst (petal R d i) := neighbours geo d deg i 5 l r
        obtain ⟨z,xz,ne,h⟩ := need _ s (f.spoke i).symm both
        have out : z ∉ core G d.fst :=
          not_or.mpr ⟨ne,fun e => by have := both z xz e; omega⟩
        rcases Fan.thin geo d deg i s z out xz with e|e <;> rw [e] at h <;>
          simp only [l,s,r,h,true_and,↓reduceIte] <;> omega
      simp only [r,↓reduceIte]
      omega
    simp only [s,↓reduceIte]
    omega
  simp only [l,↓reduceIte]
  omega

theorem pay (high : 7 ≤ G.degree d.fst) (i : Index n) :
    let t := mark G (petal R d) (Fan.before geo d deg)
    t (i - 1) + t i ≤ fee G d.fst (petal R d i) := by
  have f := Fan.read geo d deg
  have front := (f.link i i).mpr (.inr rfl)
  have back := (f.link i (i + 1)).mpr (.inl rfl)
  have other (j : Index n) : d.fst ≠ Fan.before geo d deg j :=
    fun e => f.outer j (.inl e.symm)
  dsimp only
  unfold mark
  rw [sub_add_cancel]
  split <;> split
  · rename_i s t
    exact fee_two G t.1 (f.spoke i).symm high front s.2.2 back t.2.2 (other _) (other _)
      (fun e => step i (f.seams e)) (neighbours geo d deg i 5 s.1 t.2.1)
  · rename_i s _
    exact fee_one G s.2.1 (f.spoke i).symm high front s.2.2 (other _)
  · rename_i _ t
    exact fee_one G t.1 (f.spoke i).symm high back t.2.2 (other _)
  exact Nat.zero_le _

end Tile
end
end FourColor.Augment.Local.Port.Wheel
