import Mettapedia.Combinatorics.WitnessRigidity.PercentCover

/-!
# The cover bound for histories with local extensions
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PercentRead
open Finset CrossRead CrossMass SkipLaw SkipTrace SkipLoad
open scoped Classical

noncomputable section


variable {I B C Y : Type*} [Fintype I] [Fintype B] [Fintype C] [Fintype Y]
variable {G : I → I → Prop} {side : I → Bool} {paint : I × I → C}
variable {k b q : ℕ} [Nonempty I]

/-- The selected subfamily for a control record can be arbitrary.
Only extensions of one history and corners of three matter. -/
theorem corner_cover (hg : Host G side paint k) (hk : 0 < k) (hr : Rich G)
    {S : Y → Bits I → Prop} {blocks : Y → Fin b → Block I}
    (hc : ∀ y, Corners G (blocks y) (S y))
    (hb : ∀ x, Legal G x → Plenty G x → ∃ y, S y x ∧ PercentRead.Fits G (blocks y) x k)
    (hn : divisor b (Fintype.card C) ^ 2 ≤ Fintype.card I) (hq : 0 < q)
    (hy : Fintype.card Y ≤ q^(b+1)) :
    2 ^ (Fintype.card I / divisor b (Fintype.card C)) < q := by
  have hp := plenty hg.toSparse hk hg.across hr Fintype.card_pos
  have hY : Nonempty Y := by
    obtain ⟨z,hz,hh⟩ := from_bulk (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1 / 200) hp)
    obtain ⟨y,_⟩ := hb z ((source_law hg.sym (fun i hi => hg.across i i hi rfl)).support hz).1 hh
    exact ⟨y⟩
  have ht := fit_capacity_on hg hk hr hc hb
  rw [Fintype.card_fin] at ht
  have hy' : (Fintype.card Y : ℝ) ≤ (q : ℝ)^(b+1) := by exact_mod_cast hy
  have hl := Real.log_le_log (by exact_mod_cast Fintype.card_pos) hy'
  rw [Real.log_pow] at hl
  exact exponent hn hq (ht.trans_le (mul_le_mul_of_nonneg_left
    (add_le_add_left (add_le_add_right hl _) _) (by positivity)))

theorem corner_count (hg : Host G side paint k) (hk : 0 < k) (hr : Rich G)
    {S : Y → Bits I → Prop} {blocks : Y → Fin b → Block I}
    (hc : ∀ y, Corners G (blocks y) (S y))
    (hb : ∀ x, Legal G x → Plenty G x → ∃ y, S y x ∧ PercentRead.Fits G (blocks y) x k)
    (hn : divisor b (Fintype.card C) ^ 2 ≤ Fintype.card I) :
    (2 ^ (Fintype.card I / divisor b (Fintype.card C)))^(b+1) < Fintype.card Y := by
  exact lt_of_not_ge (fun h => (corner_cover hg hk hr hc hb hn (by positivity) h).false)

end

end Mettapedia.Combinatorics.WitnessRigidity.PercentRead
