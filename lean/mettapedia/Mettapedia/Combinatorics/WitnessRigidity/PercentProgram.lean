import Mettapedia.Combinatorics.WitnessRigidity.PercentRich
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mettapedia.Combinatorics.WitnessRigidity.PercentExponent

/-!
# Exponential size from the accepting histories alone
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PercentRead
open Finset CrossRead CrossMass SkipLaw SkipTrace SkipLoad SkipProgram
open scoped Classical

noncomputable section

variable {I Q : Type*} [Fintype I] {G : I → I → Prop} {x : Bits I}
variable {M : Machine I Q} {k b : ℕ}

theorem segments (ha : AcceptsWithin G M (Fintype.card I / 95))
    (hk : 2 * Fintype.card I ≤ b*k) (hx : Legal G x) :
    ∃ σ : Fin (b+1) → Q, Allowance (segment M k σ) x k := by
  obtain ⟨t,ht,hr⟩ := ha x hx
  have hh := card_le_univ (SkipProgram.read M x M.start t)
  obtain ⟨he,hp,hm⟩ := padded ht (show t ≤ b*k by omega)
  refine ⟨boundaries M x b k,boundaries_pass he,segment_small _ _ _,?_⟩
  have hu := repeats_le M x b k
  change 95 * (repeated (pieces M x b k) x).card ≤ _
  omega

variable {C : Type*} [Fintype C] {side : I → Bool} {paint : I × I → C}
variable [Fintype Q] [Nonempty I]

theorem lower (h : Host G side paint k) (hr : Rich G)
    (hg : SoundRun G M) (ha : AcceptsWithin G M (Fintype.card I / 95))
    (hb : 0 < b) (hk : 2 * Fintype.card I ≤ b*k)
    (hn : divisor b (Fintype.card C) ^ 2 ≤ Fintype.card I) :
    2 ^ (Fintype.card I / divisor b (Fintype.card C)) < Fintype.card Q := by
  have hQ : Nonempty Q := ⟨M.start⟩
  have hp : 0 < k := by
    have hu : 0 < Fintype.card I := Fintype.card_pos
    by_contra! hh
    rw [show k = 0 by omega,mul_zero] at hk
    omega
  have ht := capacity h hp hr (blocks := segment M k) (segment_correct hg hb)
    (fun _ => segments ha hk)
  rw [Fintype.card_fin,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Real.log_pow] at ht
  exact exponent hn Fintype.card_pos ht

end

end Mettapedia.Combinatorics.WitnessRigidity.PercentRead
