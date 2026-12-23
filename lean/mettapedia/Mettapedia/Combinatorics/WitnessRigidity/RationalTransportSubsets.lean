import Mettapedia.Combinatorics.WitnessRigidity.RationalTransportMargins

/-!
# Eliminating edges cannot activate a new population member
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.RationalTransport
open Finset
open scoped Classical
open JointTest TreeTransport UniformTransport

variable {X Y I : Type*} [Fintype X] [Fintype Y] [Fintype I]
variable {u : I × X × Y → ℝ} {w : X ⊕ Y → ℝ}
variable {p : X → ℝ} {q : Y → ℝ}
variable [Nonempty I]

omit [Fintype I] in
theorem smaller_fst {v : I × X × Y → ℝ} (hu : Plans u (pair p q))
    (hv : Plans v w) (h : Uses u v) : Uses p (fst w) := by
  obtain ⟨i⟩ := ‹Nonempty I›
  intro x hx
  rw [← (hv.joint i).row]
  refine sum_eq_zero fun y _ => h (i,x,y) ?_
  have hle : u (i,x,y) ≤ p x := (hu.joint i).le_row x y
  exact le_antisymm (hle.trans_eq hx) (hu.nn _)

omit [Fintype I] in
theorem smaller_snd {v : I × X × Y → ℝ} (hu : Plans u (pair p q))
    (hv : Plans v w) (h : Uses u v) : Uses q (snd w) := by
  obtain ⟨i⟩ := ‹Nonempty I›
  intro y hy
  rw [← (hv.joint i).col]
  refine sum_eq_zero fun x _ => h (i,x,y) ?_
  have hle := (hu.joint i).le_col x y
  simp [pair,snd,hy] at hle
  exact le_antisymm hle (hu.nn _)

open LayerTransport

theorem small_counts (hu : Plans u w) (h : Rigid src dst u left) :
    ∃ m : ℕ, 0 < m ∧ m ≤ ceiling I (X ⊕ Y) ∧ Counts m (fst w) ∧ Counts m (snd w) ∧
      Counts m u := by
  obtain ⟨m,hm,hk,hw,he⟩ := h.precision hu
  obtain ⟨hp,hq⟩ := hu.laws
  refine ⟨m,hm,hk,grid.counts (fun x => hw (.inl x)) hp.nn,grid.counts ?_ hq.nn,
    he.counts hu.nn⟩
  intro y
  obtain ⟨a,ha⟩ := hw (.inr y)
  exact ⟨-a,by simp [snd,ha]⟩

end Mettapedia.Combinatorics.WitnessRigidity.RationalTransport
