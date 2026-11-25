/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonWordTaylor

/-!
# Holonomy along a strip of good plaquettes

Each side plaquette bounds the change of one ordered edge after transport
to its upper copy. Along a closed rim the endpoint connectors coincide.
The resulting bound on the rim chord accumulates linearly with the number
of layers of good side plaquettes.
-/

noncomputable section
set_option autoImplicit false
open scoped Quaternion

namespace Mettapedia.QuantumTheory.YangMills.WilsonCutoffHolonomy

open Finset SU2WilsonBlockPilot SU2WilsonCoordinates

private theorem prod_transport {G : Type*} [Group G] {n : ℕ} (w : Fin n → G)
    (c : ℕ → G) :
    (List.ofFn (fun i : Fin n => c i.val * w i * (c (i.val + 1))⁻¹)).prod =
      c 0 * (List.ofFn w).prod * (c n)⁻¹ := by
  induction n generalizing c with
  | zero => simp
  | succ n ih =>
    simp only [List.ofFn_succ, List.prod_cons, Fin.val_zero, Fin.val_succ, zero_add]
    have htail := ih (fun i => w i.succ) (fun i => c (i + 1))
    rw [htail]
    group

private theorem norm_relative_chord (a b : SU2) :
    ‖quaternion a - quaternion b‖ = ‖quaternion (a * b⁻¹) - 1‖ := by
  calc
    _ = ‖(quaternion a - quaternion b) * quaternion b⁻¹‖ := by
      rw [norm_mul, norm_quaternion, mul_one]
    _ = _ := by rw [sub_mul, ← quaternion_mul, ← quaternion_mul, mul_inv_cancel, quaternion_one]

/-- The chord of a closed ordered word changes by at most the sum of
the chord lengths of the side plaquettes. The endpoints of the connector
word are identified so that its transport acts by conjugation. -/
theorem abs_loop_chord_sub_le {n : ℕ} (a b : Fin n → SU2) (c : ℕ → SU2)
    (hclosed : c n = c 0) :
    |‖quaternion (List.ofFn a).prod - 1‖ - ‖quaternion (List.ofFn b).prod - 1‖| ≤
      ∑ i, ‖quaternion (a i * c (i.val + 1) * (b i)⁻¹ * (c i.val)⁻¹) - 1‖ := by
  let b' (i : Fin n) := c i.val * b i * (c (i.val + 1))⁻¹
  have hword := WilsonActionTaylor.norm_word_difference (List.ofFn (fun i => (a i, b' i)))
  simp only [List.map_ofFn, Function.comp_def, List.sum_ofFn] at hword
  have hside (i : Fin n) : ‖quaternion (a i) - quaternion (b' i)‖ =
      ‖quaternion (a i * c (i.val + 1) * (b i)⁻¹ * (c i.val)⁻¹) - 1‖ := by
    rw [norm_relative_chord]
    congr 2
    dsimp only [b']
    group
  simp_rw [hside] at hword
  have hconj : ‖quaternion (List.ofFn b').prod - 1‖ =
      ‖quaternion (List.ofFn b).prod - 1‖ := by
    rw [show (List.ofFn b').prod = _ from prod_transport b c, hclosed]
    have hunit : quaternion (c 0) * quaternion (c 0)⁻¹ = 1 := by
      rw [← quaternion_mul, mul_inv_cancel, quaternion_one]
    have hsub : quaternion (c 0 * (List.ofFn b).prod * (c 0)⁻¹) - 1 =
        quaternion (c 0) * (quaternion (List.ofFn b).prod - 1) * quaternion (c 0)⁻¹ := by
      rw [quaternion_mul, quaternion_mul, mul_sub, sub_mul, mul_one, hunit]
    rw [hsub, norm_mul, norm_mul, norm_quaternion, norm_quaternion, one_mul, mul_one]
  rw [← hconj]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  simpa only [sub_sub_sub_cancel_right] using hword

/-- On `m` layers whose side chords are at most `θ`, a rim of length `n`
loses at most `m*n*θ` of its chord. -/
theorem loop_chord_ge_of_strip {n : ℕ} (w : ℕ → Fin n → SU2) (c : ℕ → ℕ → SU2)
    {θ : ℝ} {m : ℕ} (hclosed : ∀ t < m, c t n = c t 0)
    (hside : ∀ t < m, ∀ i : Fin n,
      ‖quaternion (w t i * c t (i.val + 1) * (w (t + 1) i)⁻¹ * (c t i.val)⁻¹) - 1‖ ≤ θ) :
    ‖quaternion (List.ofFn (w 0)).prod - 1‖ - (m : ℝ) * n * θ ≤
      ‖quaternion (List.ofFn (w m)).prod - 1‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hprev := ih (fun t ht => hclosed t (ht.trans (Nat.lt_succ_self m)))
      (fun t ht => hside t (ht.trans (Nat.lt_succ_self m)))
    have hstep := (abs_loop_chord_sub_le (w m) (w (m + 1)) (c m)
      (hclosed m (Nat.lt_succ_self m))).trans
        (Finset.sum_le_sum (fun i _ => hside m (Nat.lt_succ_self m) i))
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hstep
    rw [Nat.cast_succ]
    nlinarith only [hprev, (abs_le.mp hstep).2]

end Mettapedia.QuantumTheory.YangMills.WilsonCutoffHolonomy
