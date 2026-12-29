import Mettapedia.Combinatorics.WitnessRigidity.SpliceLikelihood

/-!
# A finite positive countertest for every failed pair
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SpliceMasks
open Finset CrossRead SkipLaw
open scoped Classical

noncomputable section

open PercentRead CrossMass

variable {I : Type*} [Fintype I] {U : Bits I → Finset I} {T : I → Bits I → ℝ}
variable {m : Bits I → ℝ} {S : Finset I} {i j : I} {x y : Bits I}

variable {w : I → Bool → Bool → ℝ} {p : I → Bool → Bool}

def Preserves (U : Bits I → Finset I) :=
  ∀ m T, Distribution m → Row m T → (∑ x, m x * observedProduct T U x) = 1

def noise (n : ℕ) : ℝ := 1 / (4 * (n + 1 : ℝ))

theorem small_noise (n : ℕ) :
    0 < noise n ∧ noise n < 1 ∧ 3/4 < (1 - noise n)^n := by
  have hp : 0 < noise n := by unfold noise; positivity
  have hh : noise n < 1 := by unfold noise; rw [div_lt_iff₀ (by positivity)]; linarith
  refine ⟨hp,hh,?_⟩
  rw [sub_eq_add_neg]
  refine lt_of_lt_of_le ?_ (one_add_mul_le_pow (by linarith : (-2:ℝ) ≤ -noise n) n)
  unfold noise
  field_simp
  linarith

def near (p : I → Bool → Bool) (i : I) (c u : Bool) :=
  if u = p i c then 1 - noise (Fintype.card I) else noise (Fintype.card I)

theorem near_unit (p : I → Bool → Bool) : UnitMass (near p) := by
  intro i c
  cases h : p i c <;> simp [near,h]

theorem near_pos (p : I → Bool → Bool) (i : I) (c u : Bool) : 0 < near p i c u := by
  obtain ⟨hp,hh,_⟩ := small_noise (Fintype.card I)
  unfold near
  split <;> linarith

theorem near_heavy (h : FitsMask (mask U) x p) : 3/4 < picked (mask U) (near p) x := by
  have he (i) : near p i (mask U x i) (x i) = 1 - noise (Fintype.card I) := by
    simp [near,h i]
  simpa only [picked,he,prod_const,card_univ] using (small_noise (Fintype.card I)).2.2

theorem countertest (h : ¬ Separated (mask U)) :
    ∃ p : I → Bool → Bool, 3/2 <
      ∑ x, baseline (near p) x * observedProduct (change (near p)) U x := by
  unfold Separated at h
  push Not at h
  obtain ⟨x,y,hxy,hh⟩ := h
  let p := fun i c => if c = mask U x i then x i else y i
  have hx : FitsMask (mask U) x p := by simp [FitsMask,p]
  have hy : FitsMask (mask U) y p := by
    intro i
    by_cases he : x i = y i
    · simp [p,he]
    · simp [p,Ne.symm (hh i he)]
  refine ⟨p,?_⟩
  simp_rw [likelihood (near_pos p)]
  refine lt_of_lt_of_le ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ ({x,y} : Finset _))
    (fun z _ _ => (prod_pos (fun i _ => near_pos p i (mask U z i) (z i))).le))
  rw [sum_pair hxy]
  linarith only [near_heavy hx,near_heavy hy]

theorem universal_iff : Preserves U ↔ Separated (mask U) := by
  refine ⟨?_,fun h _ _ hm hr => normalize h hm hr⟩
  intro h
  by_contra hn
  obtain ⟨p,hp⟩ := countertest hn
  rw [h _ _ (base_law (near_unit p) (near_pos p))
    (change_row (near_unit p) (near_pos p))] at hp
  norm_num at hp

theorem stable_iff_preserving : Stable U ↔ ∀ V, Preserves V → Preserves (minus V U) := by
  simp only [universal_iff,stable_iff_subtract]

end

end Mettapedia.Combinatorics.WitnessRigidity.SpliceMasks
