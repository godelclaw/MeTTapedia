import Mettapedia.Combinatorics.WitnessRigidity.SkipProgramBlocks

/-!
# From a semantic bound on accepting histories to a control-state bound
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SkipProgram
open Finset CrossMass CrossRead SkipLaw SkipTrace SkipEdge SkipMask SkipSparse SkipLoad
open scoped Classical

variable {I Q : Type*}

noncomputable section

variable {M : Machine I Q} {x y : Bits I} {s : Q} {t u b k : ℕ}
variable {σ : Fin (b+1) → Q} {G : I → I → Prop}
variable [Fintype I] {C : Type*} {side : I → Bool} {paint : I × I → C}

/-- Every legal word must eventually reach a winning terminal with this many
extra probes at most. The time before reaching it is not prescribed. -/
def AcceptsWithin (G : I → I → Prop) (M : Machine I Q) (r : ℕ) :=
  ∀ x, Legal G x → ∃ t, accept M (run M x M.start t) ∧
    t ≤ (read M x M.start t).card + r

theorem segment_budget (ha : AcceptsWithin G M (Fintype.card I / 10000))
    (hk : 2 * Fintype.card I ≤ b*k) (hx : Legal G x) :
    ∃ σ : Fin (b+1) → Q, Budget (segment M k σ) x k := by
  obtain ⟨t,ht,hr⟩ := ha x hx
  have hh := card_le_univ (read M x M.start t)
  obtain ⟨he,hp,hm⟩ := padded ht (show t ≤ b*k by omega)
  refine ⟨boundaries M x b k,boundaries_pass he,segment_small _ _ _,?_⟩
  have hu := repeats_le M x b k
  change 10000 * (repeated (pieces M x b k) x).card ≤ _
  omega

variable [Fintype C] [Fintype Q] [Nonempty I]

theorem program_bound (h : Host G side paint k) (hg : SoundRun G M)
    (ha : AcceptsWithin G M (Fintype.card I / 10000))
    (hb : 0 < b) (hk : 2 * Fintype.card I ≤ b*k) {ℓ : ℕ}
    (hl : (2 + Fintype.card C) * b ^ 2 * ℓ ≤ Fintype.card I) :
    growth^ℓ ≤ (200 * Fintype.card ((Fin (b+1) → Q) × Report I (Fin b) C) *
      factorCount I)^48 := by
  apply h.bound (blocks := segment M k) (segment_correct hg hb) (fun _ => segment_budget ha hk)
  simpa using hl

def scale (n b c : ℕ) :=
  3200 * b ^ 2 * (c * (n*n + 1) + 2 * (n*n + 1)^3) * (n*n+1)^2

theorem program_cost (I Q C : Type*) [Fintype I] [Fintype Q] [Fintype C] (b : ℕ) :
    200 * Fintype.card ((Fin (b+1) → Q) × Report I (Fin b) C) * factorCount I =
      (((Fintype.card Q)^(b+1) * scale (Fintype.card I) b (Fintype.card C) : ℕ) : ℝ) := by
  simp [scale,factorCount,Report,Entry,Index]
  ring

theorem power (r : ℕ) : (2:ℝ)^r ≤ growth^(100000*r) := by
  rw [pow_mul]
  have hh : 2 ≤ growth ^ 100000 := by
    refine le_trans ?_ (one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ 1/100000) 100000)
    norm_num
  exact pow_le_pow_left₀ (by norm_num) hh _

theorem finite_bound (h : Host G side paint k) (hg : SoundRun G M)
    (ha : AcceptsWithin G M (Fintype.card I / 10000))
    (hb : 0 < b) (hk : 2 * Fintype.card I ≤ b*k) {r : ℕ}
    (hr : (2 + Fintype.card C) * b ^ 2 * (100000 * r) ≤ Fintype.card I) :
    2^r ≤ (Fintype.card Q ^ (b+1) * scale (Fintype.card I) b (Fintype.card C))^48 := by
  have hh := (power r).trans (program_bound h hg ha hb hk hr)
  rw [program_cost] at hh
  exact_mod_cast hh

end

end Mettapedia.Combinatorics.WitnessRigidity.SkipProgram
