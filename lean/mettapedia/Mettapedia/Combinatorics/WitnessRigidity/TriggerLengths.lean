import Mettapedia.Combinatorics.WitnessRigidity.TriggerDimensions

/-!
# Fitting a hard prefix to every sufficiently large physical length
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Trigger
open Finset CrossRead Isolation FiberLift SkipLaw ProbeProjection FiberReserve FiberCorner SkipProgram Replication PrefixFormula PrefixFormula.Scale ProbeProjection.Rows SkipHosts
open scoped Classical

noncomputable section

variable {v r B C : ℕ}

theorem between {f : ℕ → ℕ} (h : f 0 ≤ B) (ex : ∃ m, B < f (m+1)) :
    ∃ m, f m ≤ B ∧ B < f (m+1) := by
  refine ⟨Nat.find ex,?_,Nat.find_spec ex⟩
  generalize he : Nat.find ex = m
  cases m with
  | zero => exact h
  | succ k =>
    exact le_of_not_gt (Nat.find_min ex (show k < Nat.find ex by omega))

theorem choose_length (hr : 0 < r) (m₀ : ℕ) :
    ∃ B₀, ∀ B ≥ B₀, ∃ m ≥ m₀, 0 < m ∧
      physical (m+m) r ≤ B ∧ B < physical (m+m+2) r := by
  let f (k : ℕ) := physical (m₀+1+k+(m₀+1+k)) r
  refine ⟨f 0,fun B hb => ?_⟩
  have ex : ∃ m, B < f (m+1) := by
    refine ⟨B,?_⟩
    let j := m₀+1+(B+1)
    have h := (dimensions (v := j+j) (by omega) hr).2.2.2
    have hu : 100*(j+j) ≤ arity (j+j) r := Nat.le_mul_of_pos_right _ hr
    change B < physical (j+j) r
    omega
  obtain ⟨m,hu,hl⟩ := between hb ex
  exact ⟨m₀+1+m,by omega,by omega,hu,by unfold f at hl; convert hl using 2; omega⟩

/-- The extra symbol field after moving to the next even size is
controlled by the length of the current prefix. -/
theorem next_bound (hv : 2 ≤ v) (hr : 0 < r)
    (hu : physical v r ≤ B) (hl : B < physical (v+2) r) :
    B < 800*r*(v+2)*(height B+2) := by
  have he := (dimensions (by omega : 0 < v) hr).2.2.2
  have hw : arity (v+2) r ≤ 2*arity v r := by
    unfold arity
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  have ht : height (arity (v+2) r) ≤ height B := Nat.clog_mono_right 2 (by omega)
  calc
    B < _ := hl
    _ ≤ _ := (dimensions (by omega : 0 < v+2) hr).2.2.1
    _ ≤ 8*arity (v+2) r*(height B+2) := Nat.mul_le_mul
      le_rfl (Nat.add_le_add_right ht _)
    _ = _ := by unfold arity; ring

def allowance (D B : ℕ) := B / (D*(height B+2))

def divisor (C r : ℕ) := 1600*r*max ((C+1)/2) 95

theorem scale (hC : 0 < C) (heven : Even v) (h : B < 800*r*(v+2)*(height B+2)) :
    allowance (divisor C r) B ≤ v/C ∧
    2*allowance (divisor C r) B ≤ v/95 := by
  let a := allowance (divisor C r) B
  have ht : 2*a * max ((C+1)/2) 95 < v+2 := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le (800*r*(height B+2)))
    calc
      _ = a * (divisor C r * (height B+2)) := by unfold divisor; ring
      _ ≤ B := Nat.div_mul_le_self _ _
      _ < _ := h
      _ = _ := by ring
  obtain ⟨m,hm⟩ := heven
  rw [mul_assoc] at ht
  have hk : 2*a * max ((C+1)/2) 95 ≤ v := by rw [mul_assoc]; omega
  have he : a*C ≤ v := by
    have hc : C ≤ 2*max ((C+1)/2) 95 := by omega
    exact (Nat.mul_le_mul_left a hc).trans (by rwa [← mul_assoc,mul_comm a])
  have ho := (Nat.mul_le_mul_left (2*a) (le_max_right ((C+1)/2) 95)).trans hk
  exact ⟨(Nat.le_div_iff_mul_le hC).mpr he,(Nat.le_div_iff_mul_le (by decide : 0 < 95)).mpr
    ho⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.Trigger
