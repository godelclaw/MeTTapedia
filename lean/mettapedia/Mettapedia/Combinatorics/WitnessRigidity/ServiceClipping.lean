import Mettapedia.Combinatorics.WitnessRigidity.ServiceInterleave

/-!
# Turning a deficiency recurrence into an optimal service recurrence
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Service
open Finset
open scoped Classical BigOperators

noncomputable section


variable {C Z : Type*} [Fintype Z] {w : C → Z → ℚ} {k r : ℚ} {V : ℕ → ℚ → ℚ}

def clipped (V : ℕ → ℚ → ℚ) (r : ℚ) (n : ℕ) (p : ℚ) := p*r^n - V n p

theorem Bellman.clip_start (h : Bellman w k V) (r p : ℚ) :
    clipped V r 0 p = min p k := by
  rw [clipped,h.start,pow_zero,mul_one]
  rcases le_total p k with hh|hh
  · rw [max_eq_right (sub_nonpos.mpr hh),min_eq_left hh,sub_zero]
  rw [max_eq_left (sub_nonneg.mpr hh),min_eq_right hh]
  ring

theorem clip_step (hw : ∀ c, ∑ z, w c z = r) (V : ℕ → ℚ → ℚ) (n : ℕ) (p : ℚ) (c : C) :
    (∑ z, clipped V r n (p * w c z)) =
      p*r^(n+1) - ∑ z, V n (p * w c z) := by
  simp only [clipped,sum_sub_distrib,← sum_mul,← mul_sum,hw,pow_succ]
  ring

theorem Bellman.clip_sharp (h : Bellman w k V) (hw : ∀ c, ∑ z, w c z = r)
    (n : ℕ) (p : ℚ) :
    ∃ c, ∑ z, clipped V r n (p * w c z) = clipped V r (n+1) p := by
  obtain ⟨c,hc⟩ := h.sharp n p
  exact ⟨c,by rw [clip_step hw,← hc,clipped]⟩

theorem Bellman.clip (h : Bellman w k V) (hw : ∀ c, ∑ z, w c z = r)
    (hw' : ∀ c z, 0 ≤ w c z) (hk : 0 ≤ k) (J : Type*) :
    MaxValue (fun _ : J => w) (fun _ p => min p k) (fun _ => clipped V r) := by
  refine ⟨fun _ => hw',fun _ => h.clip_start r,?_,?_,fun _ => h.clip_sharp hw⟩
  · intro j n p hp
    induction n generalizing p with
    | zero => rw [h.clip_start]; exact le_min hp hk
    | succ n ih =>
      obtain ⟨c,hc⟩ := h.clip_sharp hw n p
      rw [← hc]
      exact sum_nonneg fun z _ => ih _ (mul_nonneg hp (hw' c z))
  intro j n p c
  rw [clip_step hw,clipped]
  exact sub_le_sub_left (h.lower n p c) _

end

end Mettapedia.Combinatorics.WitnessRigidity.Service
