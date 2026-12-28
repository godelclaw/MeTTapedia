import MettapediaFourColor.LocalPortThreeFivesRows

/-!
# The edge cost of a unique stripe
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


variable {S : Finset W}

theorem Rigid.price (h : Rigid H z S p) (ring : ∀ i, H.Adj (z i) (z (i + 1)))
    (f : Free a) (g : Free b) (ne : a ≠ b) :
    2 * (∑ x ∈ S, colourPrice a (p x)) ≤
      (∑ e ∈ arcs H S, edgePrice a (p e.1) (p e.2)) + 12 := by
  have cmp := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    h.paid ring f g ne i
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,smul_eq_mul,rows_sum,arc_sum] at cmp
  have pts : (∑ x ∈ S, score (board H p z a b x)) =
      ∑ x ∈ S, colourPrice a (p x) :=
    Finset.sum_congr rfl fun _ _ => single_row _ _ _ _ f g ne
  have edges : (∑ e ∈ arcs H S, score (fun i =>
      board H p z a b e.1 i && board H p z a b e.2 i)) =
      ∑ e ∈ arcs H S, edgePrice a (p e.1) (p e.2) := by
    refine Finset.sum_congr rfl fun e m => ?_
    have adj := (mem_arcs.mp m).2.2
    exact double_row _ _ _ _ _ _ f g ne (h.good adj) (h.equal_tag adj f)
  rw [pts,edges] at cmp
  exact cmp

theorem Rigid.dense (h : Rigid H z S p) (ring : ∀ i, H.Adj (z i) (z (i + 1))) :
    6 * S.card ≤ (arcs H S).card + 12 := by
  let c := ink 2
  let d := ink 3
  have f : Free c := by decide
  have g : Free d := by decide
  have ne : c ≠ d := by decide
  have both := Nat.add_le_add (h.price ring f g ne) (h.price ring g f ne.symm)
  rw [← Nat.mul_add,← Finset.sum_add_distrib] at both
  simp only [total_vertex c d _ f g ne] at both
  have edges : (∑ e ∈ arcs H S, edgePrice c (p e.1) (p e.2)) +
      (∑ e ∈ arcs H S, edgePrice d (p e.1) (p e.2)) = (arcs H S).card * 2 := by
    rw [← Finset.sum_add_distrib]
    refine Eq.trans (Finset.sum_congr rfl (g := fun _ => 2) ?_) ?_
    · exact fun _ m => total_edge _ _ _ _ f g ne (h.good (mem_arcs.mp m).2.2)
    simp
  rw [Finset.sum_const,smul_eq_mul] at both
  omega

def Alternative (H : SimpleGraph W) (S : Finset W) (p : W → Ink) (z : Fin 6 → W) :=
  ∃ q, Short H p q ∧ q ∘ z = stripe ∧ ¬Same S p q

theorem alternative (s : Watch H p z) (hp : Vertex.Proper H p)
    (ring : ∀ i, H.Adj (z i) (z (i + 1))) (ends : ∀ ⦃x y⦄, H.Adj x y → x ∈ S)
    (sparse : (arcs H S).card + 12 < 6 * S.card) : Alternative H S p z := by
  by_contra no
  have fixed : Rigid H z S p := ⟨s,hp,fun i => ends (ring i),ends,
    fun q r e => Classical.byContradiction fun diff => no ⟨q,r,e,diff⟩⟩
  exact (Nat.not_lt.mpr (fixed.dense ring)) sparse

end ThreeFives
end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
