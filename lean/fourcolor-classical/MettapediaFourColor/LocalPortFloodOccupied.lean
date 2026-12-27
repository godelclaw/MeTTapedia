import MettapediaFourColor.LocalPortFloodRaySeats

/-!
# Counting the occupied positions of two types
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Flood
open FourColor.Augment.Local.Port.Dual RimWord FourColor.Augment.Local.Port.Dual.PlanarCuts
attribute [local instance] Classical.propDecidable
variable {W : Type} {H J : SimpleGraph W} {p q : W → Ink}

open FourColor.Augment.Local.Port.Wheel
open EvenWheelBoundaryReading Fin.NatCast
open Crown (ink)
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10


/-- Each position supplies at most one object of each type. Any
excess over the number of positions forces double occupancy. -/
theorem occupied_both (P N : Finset W) (u v : W → W → Prop)
    (u_mem : ∀ a s, a ∈ P → u a s → s ∈ N)
    (v_mem : ∀ a s, a ∈ P → v a s → s ∈ N)
    (u_unique : ∀ a b s, u a s → u b s → a = b)
    (v_unique : ∀ a b s, v a s → v b s → a = b)
    (all : ∀ a ∈ P, ∃ s, u a s ∨ v a s)
    (excess : N.card + 6 ≤ P.card) :
    6 ≤ (N.filter fun s => (∃ a ∈ P, u a s) ∧ (∃ b ∈ P, v b s)).card := by
  classical
  let used (r : W → W → Prop) := N.filter fun s => ∃ a ∈ P, r a s
  let assigned (r : W → W → Prop) := P.filter fun a => ∃ s, r a s
  have bound (r) (mem : ∀ a s, a ∈ P → r a s → s ∈ N)
      (unique : ∀ a b s, r a s → r b s → a = b) :
      (assigned r).card ≤ (used r).card := by
    have find : ∀ a ∈ assigned r, ∃ s, r a s :=
      fun _ h => (Finset.mem_filter.mp h).2
    choose t spec using find
    apply Finset.card_le_card_of_injOn (fun a => if h : a ∈ assigned r then t a h else a)
    · intro a h
      have m : a ∈ assigned r := h
      have i : a ∈ P := (Finset.mem_filter.mp m).1
      simp only [SetLike.mem_coe,m,↓reduceDIte]
      exact Finset.mem_filter.mpr ⟨mem _ _ i (spec a m),a,i,spec a m⟩
    intro a h b k eq
    have i : a ∈ assigned r := h
    have j : b ∈ assigned r := k
    simp only [i,j,↓reduceDIte] at eq
    exact unique _ _ _ (spec a i) (eq.symm ▸ spec b j)
  have both : P ⊆ assigned u ∪ assigned v := by
    intro a h
    obtain ⟨s,t|t⟩ := all a h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h,s,t⟩)
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h,s,t⟩)
  have cover := (Finset.card_le_card both).trans (Finset.card_union_le _ _)
  have size := cover.trans (Nat.add_le_add (bound u u_mem u_unique) (bound v v_mem v_unique))
  rw [← Finset.card_union_add_card_inter] at size
  have mx : (used u ∪ used v).card ≤ N.card := Finset.card_le_card (Finset.union_subset
    (Finset.filter_subset _ N : used u ⊆ N) (Finset.filter_subset _ N : used v ⊆ N))
  apply le_trans (show 6 ≤ (used u ∩ used v).card by omega)
  apply Finset.card_le_card
  intro s h
  obtain ⟨i,j⟩ := Finset.mem_inter.mp h
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp i).1,(Finset.mem_filter.mp i).2,
    (Finset.mem_filter.mp j).2⟩

end Flood

end
end FourColor.Augment.Local.Port.Height
