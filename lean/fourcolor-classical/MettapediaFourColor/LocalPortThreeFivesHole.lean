import MettapediaFourColor.LocalPortThreeFivesDensity

/-!
# The deficit after deleting three degree-five vertices
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord
open Crown (ink)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

namespace Ternary
namespace ThreeFives
open EvenWheelBoundaryReading

variable {W : Type} {H : SimpleGraph W} {z : Fin 6 → W} {p q : W → Ink}
  {a b : Ink} {i j k : Fin 6}

open Vertex


attribute [local instance] Classical.propDecidable

def rectangle (G : SimpleGraph W) (S T : Finset W) :=
  ∑ x ∈ S, ∑ y ∈ T, if G.Adj x y then 1 else 0

theorem transpose (G : SimpleGraph W) (S T : Finset W) :
    rectangle G S T = rectangle G T S := by
  unfold rectangle
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  simp only [adj_comm]

theorem square_size (G : SimpleGraph W) (S : Finset W) :
    (arcs G S).card = rectangle G S S := by
  have eq := Finset.sum_boole (R := ℕ) (fun e : W × W => G.Adj e.1 e.2) (S ×ˢ S)
  rw [Finset.sum_product] at eq
  simpa only [arcs,rectangle,Nat.cast_id] using eq.symm

variable [Fintype W] [DecidableEq W] (G : SimpleGraph W) [G.LocallyFinite]

omit [DecidableEq W] in
theorem rectangle_degree (T : Finset W) :
    rectangle G T Finset.univ = ∑ x ∈ T, G.degree x := by
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_boole,← G.card_neighborFinset_eq_degree]
  simp only [Nat.cast_id]
  apply congrArg Finset.card
  ext
  simp

omit [Fintype W] [DecidableEq W] [G.LocallyFinite] in
theorem triangle_edges (T : Finset W) (size : T.card = 3) :
    rectangle G T T ≤ 6 := by
  classical
  calc
    _ ≤ ∑ _x ∈ T, 2 := by
      refine Finset.sum_le_sum fun x h => ?_
      rw [Finset.sum_boole]
      have sub : T.filter (fun y => G.Adj x y) ⊆ T.erase x := by
        intro y m
        exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp m).2.ne.symm,(Finset.mem_filter.mp m).1⟩
      exact (Finset.card_le_card sub).trans (by rw [Finset.card_erase_of_mem h,size])
    _ = _ := by simp [size]

omit [G.LocallyFinite] in
theorem rectangle_split (S T : Finset W) :
    rectangle G T S + rectangle G Tᶜ S = rectangle G Finset.univ S :=
  Finset.sum_add_sum_compl T _

theorem sparse_hole (total : (∑ x, G.degree x) + 12 = 6 * Fintype.card W)
    (T : Finset W) (size : T.card = 3) (five : ∀ x ∈ T, G.degree x = 5) :
    (arcs G Tᶜ).card + 12 < 6 * Tᶜ.card := by
  have inside := triangle_edges G T size
  have deg : rectangle G T Finset.univ = 15 := by
    rw [rectangle_degree,Finset.sum_congr rfl five,Finset.sum_const,size]
    rfl
  have all := rectangle_split G Finset.univ T
  have end1 := rectangle_split G T T
  have end2 := rectangle_split G Tᶜ T
  rw [rectangle_degree G Finset.univ,transpose G Tᶜ] at all
  rw [transpose G Finset.univ T,transpose G Tᶜ T] at end1
  rw [square_size,Finset.card_compl]
  omega

end ThreeFives
end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
