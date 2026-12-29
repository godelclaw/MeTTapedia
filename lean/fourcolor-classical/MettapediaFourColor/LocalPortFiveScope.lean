import MettapediaFourColor.LocalPortFivePlan

/-!
# Charging every vertex seen along possible routes

A hole counts every vertex in the closed neighbourhood of its
component. Different locations of one hole cost only one unit at a
common vertex. Different holes pay separately there.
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

variable [G.LocallyFinite] [Finite W] [DecidableEq W]

def sees (G : SimpleGraph W) [G.LocallyFinite] (s : Finset W) (x h : W) :=
  ∃ y, (links G s).Reachable x y ∧ (y = h ∨ G.Adj h y)

theorem links_mem (m : x ∈ s) (walk : (links G s).Reachable x y) : y ∈ s := by
  rw [reachable_iff_reflTransGen] at walk
  induction walk with
  | refl => exact m
  | tail _ e _ => exact e.2.2.1

theorem sees_inside (m : x ∈ s) (n : h ∈ s) (a : sees G s x h) :
    (links G s).Reachable x h := by
  obtain ⟨y,w,rfl|e⟩ := a
  · exact w
  have adj : (links G s).Adj y h := ⟨e.symm.ne,links_mem m w,n,.inl e.symm⟩
  exact w.trans adj.reachable

theorem Best.range_limit (b : Best G s p t q) (d : Triple.Atlas R)
    (five : ∀ j ∈ s, G.degree j = 5) (h : W) :
    2 * (t.filter (fun x => sees G s x h)).card + 3 ≤ G.degree h := by
  by_cases inside : h ∈ s
  · have one : (t.filter (fun x => sees G s x h)).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro i mi j mj
      obtain ⟨a,u⟩ := Finset.mem_filter.mp mi
      obtain ⟨c,v⟩ := Finset.mem_filter.mp mj
      exact b.single_component d five a c
        ((sees_inside (b.sub a) inside u).trans (sees_inside (b.sub c) inside v).symm)
    rw [five h inside]
    omega
  have sub : t.filter (fun x => sees G s x h) ⊆ t.filter (touches G s h) := by
    intro i m
    obtain ⟨hi,y,w,rfl|e⟩ := Finset.mem_filter.mp m
    · exact (inside (links_mem (b.sub hi) w)).elim
    exact Finset.mem_filter.mpr ⟨hi,y,w,e⟩
  exact le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Finset.card_le_card sub)) _)
    (b.across d five h)

theorem Best.range_price (b : Best G s p t q) (d : Triple.Atlas R)
    (five : ∀ j ∈ s, G.degree j = 5) (a : Finset W) (w : W → ℕ) :
    (∑ x ∈ t, ∑ h ∈ a, if sees G s x h then w h else 0) ≤
      ∑ h ∈ a, capacity G h * w h := by
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro h _
  rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul]
  apply Nat.mul_le_mul_right
  have := b.range_limit d five h
  unfold capacity
  omega

end
end FourColor.Augment.Local.Port.Dual.Moment.Pentads
