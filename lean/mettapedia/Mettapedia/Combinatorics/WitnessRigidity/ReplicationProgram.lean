import Mettapedia.Combinatorics.WitnessRigidity.PercentCover
import Mettapedia.Combinatorics.WitnessRigidity.ReplicationSites

/-!
# An exponential bound with no time limit on retesting
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Replication
open Finset CrossRead CrossMass SkipTrace SkipProgram SkipLaw SkipSparse SkipLoad PercentRead
open scoped Classical

noncomputable section

variable {I Q : Type*} {M : Machine I Q} {x y : Bits I} {s q : Q}
variable {t u v k b i j : ℕ}

variable [Fintype I] {G : I → I → Prop}

/-- At the chosen cut times, the only resource charged to the input is
the set of sites used by at least two blocks. -/
theorem Within.fits (h : Within M x (Fintype.card I / 95)) (hb : Fintype.card I < b*k)
    (G : I → I → Prop) :
    ∃ σ : Fin (b+1) → Q, PercentRead.Fits G (window M σ) x k := by
  obtain ⟨t,ht,hr⟩ := h.first
  have hg := clock_cuts M x t hb
  refine ⟨marks M x b (clock M x t k),fits_of_repeated (ht.pass hg) ?_ ?_⟩
  · intro a
    exact ht.small hb a _ (fun _ hi => (in_pool.mp hi).1)
  · have hh := (card_le_card (ht.repeated_sub hg)).trans hr
    change 95 * (repeated (Replication.pieces M x b (clock M x t k)) x).card ≤ _
    omega

variable {C : Type*} [Fintype C] {side : I → Bool} {paint : I × I → C}
variable [Fintype Q] [Nonempty I]

/-- An accepted word may choose its own cut positions. Only the states at
these cuts are charged, even when individual windows have unbounded length. -/
theorem cut_bound (h : Host G side paint k) (hr : Rich G)
    (hg : SoundRun G M) (hb : 0 < b) (hk : 0 < k)
    (hf : ∀ x, Legal G x → Plenty G x → ∃ σ : Fin (b+1) → Q,
      PercentRead.Fits G (window M σ) x k)
    (hn : divisor b (Fintype.card C) ^ 2 ≤ Fintype.card I) :
    2 ^ (Fintype.card I / divisor b (Fintype.card C)) < Fintype.card Q := by
  have : Nonempty Q := ⟨M.start⟩
  exact fit_bound h hk hr (correct hg hb) hf hn

theorem lower (h : Host G side paint k) (hr : Rich G)
    (hg : SoundRun G M) (ha : ∀ x, Legal G x → Within M x (Fintype.card I / 95))
    (hk : Fintype.card I < b*k) (hn : divisor b (Fintype.card C) ^ 2 ≤ Fintype.card I) :
    2 ^ (Fintype.card I / divisor b (Fintype.card C)) < Fintype.card Q := by
  have hb : 0 < b := Nat.pos_of_ne_zero (by intro h; simp [h] at hk)
  have ht : 0 < k := Nat.pos_of_ne_zero (by intro h; simp [h] at hk)
  exact cut_bound h hr hg hb ht (fun x hx _ => (ha x hx).fits hk G) hn

end

end Mettapedia.Combinatorics.WitnessRigidity.Replication
