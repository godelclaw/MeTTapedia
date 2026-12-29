import MettapediaFourColor.LocalPortFiveScope

/-!
# Euler bounds the sum of closed neighbourhood sizes

Each component that still carries a vacancy uses at least six sites.
Charging its full neighbourhood gives the extra cost of mobility.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Pentads
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap EvenWheelBoundaryReading
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {W : Type} {G : SimpleGraph W} {R : Data G}
  {t s u : Finset W} {h x y : W} {p q r : W → Ink}

variable [G.LocallyFinite] [Fintype W]

def footprint (G : SimpleGraph W) [G.LocallyFinite] [Fintype W] (s : Finset W) (x : W) :=
  Finset.univ.filter (sees G s x)

theorem footprint_size [DecidableEq W] (five : G.degree x = 5) (s : Finset W) :
    6 ≤ (footprint G s x).card := by
  have sub : insert x (G.neighborFinset x) ⊆ footprint G s x := by
    intro i hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,.rfl,?_⟩
    rcases Finset.mem_insert.mp hi with rfl|e
    · exact .inl rfl
    exact .inr ((mem_neighborFinset _ _ _).mp e).symm
  have a := Finset.card_le_card sub
  rw [Finset.card_insert_of_notMem (notMem_neighborFinset_self _ _),
    card_neighborFinset_eq_degree,five] at a
  exact a

theorem Best.area [DecidableEq W] (b : Best G s p t q) (d : Triple.Atlas R)
    (five : ∀ j ∈ s, G.degree j = 5)
    (euler : (∑ x, G.degree x) + 12 = 6 * Fintype.card W) :
    6 * t.card ≤ (∑ x ∈ t, (footprint G s x).card) ∧
    2 * (∑ x ∈ t, (footprint G s x).card) + 12 + (evenSites G).card ≤
      3 * Fintype.card W := by
  constructor
  · rw [mul_comm,← smul_eq_mul,← Finset.sum_const]
    exact Finset.sum_le_sum fun x m => footprint_size (five _ (b.sub m)) s
  have step (h : W) (_ : h ∈ Finset.univ) : 2 * capacity G h + 3 +
      (if G.degree h % 2 = 0 then 1 else 0) ≤ G.degree h := by
    have := b.range_limit d five h
    unfold capacity
    split <;> omega
  have sum := Finset.sum_le_sum step
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    ← Finset.sum_filter] at sum
  simp only [Finset.sum_const,smul_eq_mul,mul_one,Finset.card_univ] at sum
  have price := b.range_price d five Finset.univ (fun _ => 1)
  simp only [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one] at price
  have use : (∑ x ∈ t, (footprint G s x).card) ≤ ∑ h, capacity G h := price
  unfold evenSites
  omega

end
end FourColor.Augment.Local.Port.Dual.Moment.Pentads
