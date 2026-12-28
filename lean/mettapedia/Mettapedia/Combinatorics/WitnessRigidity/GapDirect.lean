import Mettapedia.Combinatorics.WitnessRigidity.SkipEdgeDirect
import Mettapedia.Combinatorics.WitnessRigidity.GapCells

/-!
# The gap allowance on an induced matching after conditioning
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.RereadGap
open Finset CrossRead CrossMass SkipLaw SkipTrace SkipEdge
open scoped Classical

noncomputable section

variable {I B : Type*} [Fintype I] [Fintype B]
variable {G : I → I → Prop} {x y z : Bits I} {U F : Finset I}
variable {d : B → Block I} {a c : B} {w m : Bits I → ℝ} {P : Bits I → Prop}
variable {H K : Finset (I × I)} {side : I → Bool} {t : Bool}
variable {h r e ℓ k g D : ℕ}
variable [Nonempty I]

theorem direct_test (hg : Allows G g d) (hi : Induced G H)
    (hp : Pins G (freeze G H (outside d a c) z) z m) (hn : a ≠ c)
    (hP : ∀ x, P x → Direct G H d a c h r x)
    (hd : 0 < D) (hb : Fintype.card I ≤ 2*D*k) (hu : 8*D*g ≤ k) :
    (bulk m P)^3 * ratio^h ≤ 2^(2*k) * ratio^(2*r) := by
  let K := released G H (outside d a c) z
  let w := keep m P
  have H' : Histories d a c (excluded K) z w := by
    refine supported hp (Subset.refl _) (fun x _ hx => (hP _ hx).pass) ?_
    intro x hx _
    have he := (hp.support hx).2
    have hu := stable_out d a c z x (fun _ hh => he _ (frozen_outer _ _ _ _ hh))
    rw [hu]
    exact frozen_outer _ _ _ _
  have hk : Induced G K := hi.freePart _ _
  have he (x) (hx : w x ≠ 0) : K = released G H (outside d a c) x :=
    (hi.release (stable_out d a c) (hp.support (kept hx).1).2).symm
  have hsel (x) (hx : w x ≠ 0) := hP x (kept hx).2
  have hh : ∀ x, w x ≠ 0 → ∃ u v : Fin h → I, Selected G K d a c z x u v :=
    fun x hx => selection hk hp.sym hn (H'.frozen _ hx) (he _ hx) (hsel _ hx).all
  choose! u v hv using hh
  have hs := H'.separate fun x hx _ ha hc =>
    overlap_control (hsel _ hx).clean (he x hx) ha hc
  rw [← Fintype.card_fin h,ratio]
  refine (hg.safe H').edge_savings H'.slice hp.toDistribution (keep_le hp.pos _)
    (deterministic _ H'.frozen) (deterministic _ H'.frozen) hs
    (by norm_num) hk.pairs (hi.bonds hp) ?_ (by norm_num) ?_ (u := u) (v := v) hv hd hb hu
  · intro x hx
    rw [reads_id _ (H'.frozen _ hx),reads_id _ (H'.frozen _ hx)]
    exact no_exterior _ _ _ _ _
  · intro x hx
    rw [reads_id _ (H'.frozen _ hx),reads_id _ (H'.frozen _ hx)]
    exact (active_control (hsel _ hx).clean _ (he x hx)).trans_eq (hsel _ hx).active

theorem direct_bulk (hg : Allows G g d) (hi : Induced G H)
    (hs : ∀ i j, G i j → G j i) (hl : ∀ i, ¬ G i i) (hn : a ≠ c)
    (hP : ∀ x, P x → Direct G H d a c h r x)
    (hd : 0 < D) (hb : Fintype.card I ≤ 2*D*k) (hu : 8*D*g ≤ k) :
    (bulk (base G) P)^3 * ratio^h ≤ 2^(2*k) * ratio^(2*r) := by
  have hp := bulk_pos (base_pins hs hl).pos P
  have hr : 0 < ratio := by norm_num [ratio]
  rcases hp.eq_or_lt with he|he
  · rw [← he,zero_pow (by decide : 3 ≠ 0),zero_mul]
    positivity
  obtain ⟨z,m,_,hm,hb'⟩ := condition hs hl (hi.stable (stable_out d a c)) he
  exact le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp hb' 3)
    (pow_nonneg hr.le _)) (direct_test hg hi hm hn hP hd hb hu)

end

end Mettapedia.Combinatorics.WitnessRigidity.RereadGap
