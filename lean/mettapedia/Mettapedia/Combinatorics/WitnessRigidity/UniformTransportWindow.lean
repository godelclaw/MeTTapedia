import Mathlib.Logic.Equiv.Fin.Rotate
import Mettapedia.Combinatorics.WitnessRigidity.UniformTransportEmpirical

/-!
# What can be certified by small uniform populations?
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.UniformTransport
open Finset JointTest TreeTransport
open scoped Classical


variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Every pair of equally sized uniform subpopulations in the budget. -/
def Tested (c d e : X → Y → ℝ) (m : ℕ) (K : ℝ) : Prop :=
  ∀ (s : Finset X) (t : Finset Y), s.Nonempty → s.card = t.card → s.card ≤ m →
    excess c d e (uniform s) (uniform t) ≤ K

variable {c d e : X → Y → ℝ} {K : ℝ} {m : ℕ}

theorem Tested.lists (h : Tested c d e m K) (hm : 0 < m) (f : Fin m → X) (g : Fin m → Y)
    (τ : Equiv.Perm (Fin m)) :
    ∃ π, Joint (tally f) (tally g) π ∧
      cost π c ≤ (∑ i, d (f i) (g i)) + (∑ i, e (f (τ i)) (g i)) + K*m := by
  have hn : (0:ℝ) < m := by positivity
  have hp := tally_law f hn (by simp)
  have hq := tally_law g hn (by simp)
  obtain ⟨s,hs,t,_,hs',hc,hu⟩ := uniform_witness hp hq c d e
  have hl : s.card ≤ m := le_trans (card_le_card (hs.trans (tally_live _ _)))
    (card_image_le.trans (by simp))
  have hk := hu.trans (h s t hs' hc hl)
  obtain ⟨π,hπ,he⟩ := attained hp hq c
  have hπ' := scale hπ hn.le
  simp only [smul_smul,mul_inv_cancel₀ hn.ne',one_smul] at hπ'
  refine ⟨_,hπ',?_⟩
  have hd := value_le hp hq (scale (tally_joint f g) (inv_nonneg.mpr hn.le)) d
  have hτ := tally_joint (f ∘ τ) g
  rw [tally_equiv] at hτ
  have hv := value_le hp hq (scale hτ (inv_nonneg.mpr hn.le)) e
  rw [cost_scale,tally_cost] at hd hv
  rw [cost_scale,he]
  have hd' := (le_inv_mul_iff₀ hn).mp hd
  have hv' := (le_inv_mul_iff₀ hn).mp hv
  unfold excess at hk
  dsimp only [Function.comp_apply] at hv'
  linarith [mul_le_mul_of_nonneg_left hk hn.le]

def Swing (e : X → Y → ℝ) (R : ℝ) := ∀ x x' y, e x y ≤ e x' y + R

variable {I : Type*} {R : ℝ}

omit [Fintype X] [Fintype Y] in
theorem close_window (he : Swing e R) (hm : 0 < m) (f : I → X) (g : I → Y)
    (σ : Equiv.Perm I) (z : I) :
    (∑ i : Fin m, e (f ((σ^[((finRotate m i).val)]) z)) (g ((σ^[i.val]) z))) ≤
      (∑ i : Fin m, e (f (σ ((σ^[i.val]) z))) (g ((σ^[i.val]) z))) + R := by
  cases m with
  | zero => omega
  | succ k =>
    rw [← sum_erase_add _ _ (mem_univ (Fin.last k)),← sum_erase_add _ (fun i : Fin (k+1) =>
      e (f (σ ((σ^[i.val]) z))) (g ((σ^[i.val]) z))) (mem_univ (Fin.last k)),add_assoc]
    refine add_le_add (sum_le_sum ?_) (he _ _ _)
    rintro ⟨i,hi⟩ h
    have hh : i < k := by
      have hn : i ≠ k := fun he => (mem_erase.mp h).1 (Fin.ext he)
      omega
    rw [finRotate_of_lt hh]
    simp [Function.iterate_succ_apply']

theorem Tested.window (h : Tested c d e m K) (hm : 0 < m) (he : Swing e R)
    (f : I → X) (g : I → Y) (σ : Equiv.Perm I) (z : I) :
    ∃ π, Joint (tally fun i : Fin m => f ((σ^[i.val]) z))
      (tally fun i : Fin m => g ((σ^[i.val]) z)) π ∧
      cost π c ≤ (∑ i : Fin m, d (f ((σ^[i.val]) z)) (g ((σ^[i.val]) z))) +
        (∑ i : Fin m, e (f (σ ((σ^[i.val]) z))) (g ((σ^[i.val]) z))) + R + K*m := by
  obtain ⟨π,hπ,hh⟩ := h.lists hm (fun i => f ((σ^[i.val]) z)) (fun i => g ((σ^[i.val]) z))
    (finRotate m)
  exact ⟨π,hπ,by linarith [close_window he hm f g σ z]⟩


end Mettapedia.Combinatorics.WitnessRigidity.UniformTransport
