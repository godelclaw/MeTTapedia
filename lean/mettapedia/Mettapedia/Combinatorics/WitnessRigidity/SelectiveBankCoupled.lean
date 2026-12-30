import Mettapedia.Combinatorics.WitnessRigidity.SelectiveBankExposure

/-!
# Many blank answers survive a sparse input off the heavy sites
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SelectiveBank
open Finset CrossRead SkipLaw RereadGap FiniteCoupling Isolation CrossMass Concentration PromiseDepth Real
open scoped Classical

noncomputable section

variable {I W K Ω : Type*} [Fintype I] [Fintype Ω] {G : I → I → Prop}
variable {R : Bits I → W → Prop} {d : W} {F : K → Finset W} {x : Bits I}
variable {μ : Ω → ℝ} {a : Ω → K} {U : Ω → Finset I} {t : ℝ}

def mute (H : Finset I) (x : Bits I) : Bits I := fun i =>
  if i ∈ H then false else x i

def fraction (t : ℝ) := 1/(48*t)

omit [Fintype Ω] in
theorem encounter (U : Ω → Finset I) (x : Bits I) (V : Finset I) (ω : Ω) :
    hit (¬Agrees (U ω) (mute V x)) ≤
      ∑ i ∈ PromiseDepth.positives x \ V, hit (i ∈ U ω) := by
  by_cases he : Agrees (U ω) (mute V x)
  · rw [hit_false (not_not.mpr he)]
    exact sum_nonneg fun _ _ => hit_nonneg _
  rw [hit_true he]
  unfold Agrees at he
  push Not at he
  obtain ⟨i,hi,hx⟩ := he
  have hn : i ∉ V := fun hv => hx (by simp [mute,hv])
  have hy : x i = true := Bool.eq_true_of_not_eq_false (by simpa [mute,hn] using hx)
  have hh : i ∈ PromiseDepth.positives x \ V :=
    mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,hy⟩,hn⟩
  rw [← hit_true hi]
  exact single_le_sum (f := fun i => hit (i ∈ U ω)) (fun _ _ => hit_nonneg _) hh

theorem TraceLaw.exposed {ε : ℝ} [Nonempty I] (h : TraceLaw R F μ U a t) (ht : 0 < t)
    (hx : (weight x:ℝ) ≤ ε*Fintype.card I) :
    mean μ (fun ω => hit (¬Agrees (U ω) (mute (heavy μ U t) x))) ≤ 8*t*ε := by
  let V := heavy μ U t
  let S := PromiseDepth.positives x \ V
  have hs : (S.card:ℝ) ≤ ε*Fintype.card I := by
    have hh := card_le_card (show S ⊆ PromiseDepth.positives x from sdiff_subset)
    rw [(PromiseDepth.counts x).1] at hh
    exact le_trans (by exact_mod_cast hh : (S.card:ℝ) ≤ weight x) hx
  have hp : (0:ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  apply (mean_support (g := fun ω => ∑ i ∈ S, hit (i ∈ U ω)) h.law
    (fun ω _ => encounter U x V ω)).trans
  rw [mean_sum]
  apply le_of_mul_le_mul_left _ hp
  rw [mul_sum]
  apply (sum_le_sum (g := fun _ => 8*t) (s := S) ?_).trans
  · rw [sum_const,nsmul_eq_mul]
    apply (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ 8*t)).trans
    exact le_of_eq (by ring)
  intro i hi
  exact le_of_not_gt fun h => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _,h⟩)

theorem TraceLaw.encounter_le [Nonempty I] (h : TraceLaw R F μ U a t) (ht : 0 < t)
    (hx : (weight x:ℝ) ≤ fraction t*Fintype.card I) :
    mean μ (fun ω => hit (¬Agrees (U ω) (mute (heavy μ U t) x))) ≤ 1/6 := by
  exact (h.exposed ht hx).trans (by unfold fraction;field_simp;linarith)

end

end Mettapedia.Combinatorics.WitnessRigidity.SelectiveBank
