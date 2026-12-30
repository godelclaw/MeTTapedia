import Mathlib.Analysis.Real.Sqrt
import Mettapedia.Combinatorics.WitnessRigidity.ArraySpreadDemand

/-!
# The limiting positive root and a strict finite test
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArraySpread
open Finset Module
open scoped Classical

noncomputable section

variable {I J K : Type} {S T U V W X Y : Finset J} {i j : I} {x y : J}
variable {d n m t k r a b h l q p u v s : ℕ} {G H A B : Finset I} {Z F : I → Finset J}


open Real Filter Topology
variable {x y a c α β D C : ℝ} {M N W : ℕ → ℕ} {X Y : ℕ → ℝ}


def curve (α : ℝ) := (1 + √(1+4*α^2))/2

theorem curve_ge (α : ℝ) : 1 ≤ curve α := by
  have hh := Real.sqrt_le_sqrt (show (1:ℝ) ≤ 1+4*α^2 by nlinarith [sq_nonneg α])
  rw [Real.sqrt_one] at hh
  unfold curve
  linarith

theorem below (hc : 1 ≤ C) : C < curve α ↔ C^2 < C + α^2 := by
  unfold curve
  rw [show C < (1 + √(1+4*α^2))/2 ↔ 2*C-1 < √(1+4*α^2) by constructor <;> intro <;> linarith,
      Real.lt_sqrt (by linarith)]
  constructor <;> intro <;> linarith

theorem strict_test (hc : 1 ≤ C) (ha : 0 ≤ α) (h : C < curve α) :
    ∃ (p : ℕ) (β : ℝ), 3 ≤ p ∧ 0 ≤ β ∧ β < α ∧ C^2 < relation C β (1/p) := by
  have hh := (below hc).mp h
  have ha' : 0 < α := by
    by_contra! h'
    have he := le_antisymm h' ha
    rw [he] at hh
    nlinarith
  have ht : Tendsto (fun p : ℕ => 1/(p:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have ht' : Tendsto (fun p : ℕ => relation C (α-1/p) (1/p)) atTop (𝓝 (C + α^2)) := by
    have hh := (show Continuous (fun x : ℝ => relation C (α-x) x) by
      unfold relation
      fun_prop).tendsto 0
    simpa [Function.comp_def,relation] using hh.comp ht
  obtain ⟨p,hp,hβ,he⟩ := ((eventually_ge_atTop (3:ℕ)).and
    ((ht.eventually (gt_mem_nhds ha')).and (ht'.eventually (lt_mem_nhds hh)))).exists
  have hp' : 0 < (p:ℝ) := by exact_mod_cast (by omega : 0 < p)
  exact ⟨p,α-1/p,hp,sub_nonneg.mpr (le_of_lt hβ),
    sub_lt_self α (by positivity),he⟩

theorem extend_test (hp : 3 ≤ p) (hy : 0 ≤ y) (hc : 1 ≤ C) (hm : y ≤ C)
    (ht : relation y β (1/p) ≤ y^2) :
    relation C β (1/p) ≤ C^2 := by
  have hp' : 3 ≤ (p:ℝ) := by exact_mod_cast hp
  have he : 1/(p:ℝ) ≤ 1 := (div_le_iff₀ (by linarith : 0 < (p:ℝ))).mpr (by linarith)
  have he' : 0 ≤ 1/(p:ℝ) := by positivity
  have hh : (1-1/(p:ℝ))*(1-2*(1/p))^2 ≤ 1 := by
    have hh : (1-2*(1/(p:ℝ)))^2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg (1-2*(1/(p:ℝ)))]
  unfold relation at *
  linarith [mul_nonneg (sub_nonneg.mpr hm) (show
    0 ≤ C+y-(1-1/(p:ℝ))*(1-2*(1/p))^2 by linarith)]

end

end Mettapedia.Combinatorics.WitnessRigidity.ArraySpread
