import MettapediaFourColor.LocalPortHaloScore

/-!
# Equality forces exactly the central choices

Every unit of charge has a destination. To attain the bound every
destination must be full. Taking a vertex on C would then force
two adjacent columns to take Y, leaving their common X short.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Halo
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Ring
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open LowFaces EndPiece
variable {I : Type} {s : Equiv.Perm I} {i j : I}

open Place
variable {w : Place I → ℕ}
variable [Fintype I] [Nonempty I]

omit [Nonempty I] in
private theorem full {f : I → ℕ} {d : Bool} (le : ∀ i, f i ≤ price d)
    (sat : ∑ _ : I, price d ≤ ∑ i, f i) (i : I) : f i = price d := by
  by_contra ne
  exact (not_lt_of_ge sat) (Finset.sum_lt_sum (fun j _ => le j)
    ⟨i,Finset.mem_univ _,lt_of_le_of_ne (le i) ne⟩)

theorem Picks.bound (h : Picks s w) (d : Bool) : score d w ≤ score d (center : Place I → ℕ) := by
  have a : ∑ i, faceCharge d s w i ≤ ∑ _ : I, price d :=
    Finset.sum_le_sum (fun i _ => h.front i d)
  have b : ∑ i, backCharge d s w i ≤ ∑ _ : I, price d :=
    Finset.sum_le_sum (fun i _ => h.back i d)
  have := h.end_bound d
  have := conservation s w d
  have := budget (I := I) d
  omega

theorem Picks.unique (h : Picks s w) (d : Bool)
    (top : score d (center : Place I → ℕ) ≤ score d w) : w = center := by
  have a : ∑ i, faceCharge d s w i ≤ ∑ _ : I, price d :=
    Finset.sum_le_sum (fun i _ => h.front i d)
  have b : ∑ i, backCharge d s w i ≤ ∑ _ : I, price d :=
    Finset.sum_le_sum (fun i _ => h.back i d)
  have t := h.end_bound d
  have exactSum := conservation s w d
  have cap := budget (I := I) d
  have f := full (d := d) (f := faceCharge d s w) (fun j => h.front j d) (by omega)
  have g := full (d := d) (f := backCharge d s w) (fun j => h.back j d) (by omega)
  have tight : tip d w = limit d I := by omega
  have C (i) := h.tight_cycle i d (f i) g
  have R (i) : w (r i) = 1 := by
    obtain ⟨j,rfl⟩ := s.surjective i
    exact h.tight_back j d (g j) (C j) (C _)
  have X (i) := h.tight_front i d (f i) (R i) (R _)
  funext k
  cases k with
  | c i => exact C i
  | r i => exact R i
  | x i => exact X i
  | u i =>
    have p := h (.ux i)
    rw [X] at p
    exact show w (u i) = 0 by omega
  | y i =>
    have p := h (.yr i)
    rw [R] at p
    exact show w (y i) = 0 by omega
  | q i =>
    have p := h (.qr i)
    rw [R] at p
    exact show w (q i) = 0 by omega
  | pole =>
    have zero : row w c = 0 := Finset.sum_eq_zero (fun i _ => C i)
    change w pole = 1
    cases d <;> simpa [tip,limit,zero] using tight

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Halo
