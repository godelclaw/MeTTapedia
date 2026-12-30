import Mettapedia.Combinatorics.WitnessRigidity.PercentExperiment

/-!
# The matching inequality under the original input distribution
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PercentRead
open Finset CrossRead CrossMass SkipLaw SkipTrace SkipEdge
open scoped Classical

noncomputable section

variable {I B : Type*} {G : I → I → Prop} {x y z : Bits I} {i j : I}
variable {H K T : Finset (I × I)} {p q : I × I} {m : Bits I → ℝ}
variable {d : B → Block I} {a c : B} [Fintype I] [Fintype B] {h r e f : ℕ}

variable {P : Bits I → Prop}

theorem trial_for {D : I → I → Prop} (hc : Correct D d) (hg : Induced G H)
    (hy : m y ≠ 0) (hk : K = released G H (outside d a c) z)
    (hm : Law G (excluded K) z 179 m)
    (ht : Distribution (tilted m K T y))
    (hP : ∀ x, P x → Profile G H d a c h r e f x) :
    Trial G H K T d a c h r e f y (tilted m K T y)
      (keep (tilted m K T y) (fun x => P x ∧ good G H d a c T x)) D := by
  have he (x) (hx : m x ≠ 0) : K = released G H (outside d a c) x := by
    have hu := (hm.support hx).2
    rw [hk] at hu ⊢
    exact (hg.release (stable_out d a c) hu).symm
  have hl := hg.sub (show K ⊆ H from hk ▸ filter_subset _ _)
  have ho : Law G (excluded (K \ T)) y 17900 (tilted m K T y) := by
    rw [show (17900:ℝ) = 100*179 by norm_num]
    exact tilt_law hl hm ht
  refine ⟨hl.sub sdiff_subset,ho,?_,?_,keep_le ht.pos _,
    fun x hx => hP _ (kept hx).2.1,fun x hx => (kept hx).2.2,
    fun x hx => (tilted_support (kept hx).1).2.1,
    fun x hx => he _ (tilted_support (kept hx).1).1⟩
  · intro p hp
    have hu := (mem_sdiff.mp hp).1
    rw [he y hy] at hu
    exact (mem_filter.mp hu).2.2.2
  · refine ⟨hc,keep_pos ht.pos _,fun x hx => (hP _ (kept hx).2.1).pass,
      fun x hx => (ho.support (kept hx).1).2,?_⟩
    intro x hx
    refine Subset.trans ?_ (excluded_more (sdiff_subset (s := K) (t := T)))
    rw [he x (tilted_support (kept hx).1).1]
    exact frozen_outer _ _ _ _

/-- Both conditioning steps act on the original law before the event
of sufficient revelation is imposed. -/
theorem direct_on (hc : Corners G d P) (hg : Induced G H)
    (hs : ∀ i j, G i j → G j i) (hl : ∀ i, ¬ G i i) (hn : a ≠ c)
    (hP : ∀ x, P x → Profile G H d a c h r e f x) :
    ((99/100:ℝ)^f / 2 * bulk (source G) P)^3 * (1+rare)^h * (1-rare)^(4*r) ≤
      (1+rare)^(2*(e/50)) := by
  have hm := source_law hs hl
  have hp := bulk_pos hm.pos P
  have hu : 0 < 1+rare := by norm_num [rare]
  have hv : 0 < 1-rare := by norm_num [rare]
  rcases hp.eq_or_lt with he|he
  · rw [← he,mul_zero,zero_pow (by decide : 3 ≠ 0),zero_mul,zero_mul]
    positivity
  obtain ⟨z,m,_,_,hm',hb⟩ := hm.pin (hg.stable (stable_out d a c)) (fun _ => empty_subset _) he
  let K := released G H (outside d a c) z
  have hr (x) (hx : m x ≠ 0) (hh : P x) :
      spent G H d a c x ⊆ occupied K x ∧ lit G H d a c x ⊆ occupied K x ∧
        Disjoint (lit G H d a c x) (spent G H d a c x) ∧ (spent G H d a c x).card ≤ f := by
    have hg' : K = released G H (outside d a c) x :=
      (hg.release (stable_out d a c) (hm'.support hx).2).symm
    rw [hg']
    obtain ⟨hh₁,hh₂,hh₃⟩ := reveal_sets (G := G) (H := H) (x := x) (d := d) hn
    exact ⟨hh₁,hh₂,hh₃,(hP _ hh).charge⟩
  obtain ⟨T,y,hy,_,_,_,ht,hδ⟩ := reveal hm'.toDistribution (he.trans_le hb) hr (showPins K)
  have ht' := trial_for (D := fun _ _ => False) (fun _ _ _ _ h => h.elim)
    hg hy (K := K) rfl hm' ht hP
  refine le_trans ?_ (ht'.saving_on hn hc fun _ h => (kept h).2.1)
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (mul_nonneg (by positivity) he.le) ?_ _) (by positivity)) (by positivity)
  exact (mul_le_mul_of_nonneg_left hb (by positivity)).trans hδ

theorem trial (hc : Correct G d) (hg : Induced G H)
    (hy : m y ≠ 0) (hk : K = released G H (outside d a c) z)
    (hm : Law G (excluded K) z 179 m)
    (ht : Distribution (tilted m K T y))
    (hP : ∀ x, P x → Profile G H d a c h r e f x) :
    Trial G H K T d a c h r e f y (tilted m K T y)
      (keep (tilted m K T y) (fun x => P x ∧ good G H d a c T x)) :=
  trial_for hc hg hy hk hm ht hP

theorem direct (hc : Correct G d) (hg : Induced G H)
    (hs : ∀ i j, G i j → G j i) (hl : ∀ i, ¬ G i i) (hn : a ≠ c)
    (hP : ∀ x, P x → Profile G H d a c h r e f x) :
    ((99/100:ℝ)^f / 2 * bulk (source G) P)^3 * (1+rare)^h * (1-rare)^(4*r) ≤
      (1+rare)^(2*(e/50)) :=
  direct_on (corners hc _) hg hs hl hn hP

end

end Mettapedia.Combinatorics.WitnessRigidity.PercentRead
