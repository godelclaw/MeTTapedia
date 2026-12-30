import Mettapedia.Combinatorics.WitnessRigidity.SelectiveBankCoupled

/-!
# A linear set of blank answers handles every sparse completion
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SelectiveBank
open Finset CrossRead SkipLaw RereadGap FiniteCoupling Isolation CrossMass Concentration PromiseDepth Real
open scoped Classical

noncomputable section

variable {I W K Ω : Type*} [Fintype I] [Fintype Ω] {G : I → I → Prop}
variable {R : Bits I → W → Prop} {d : W} {F : K → Finset W} {x : Bits I}
variable {μ : Ω → ℝ} {a : Ω → K} {U : Ω → Finset I} {t : ℝ}

def shared (R : Bits I → W → Prop) (F : K → Finset W) (d : W) (k : K) (x : Bits I) :=
  d ∈ F k ∧ Success (R x) F k

theorem TraceLaw.stable [Nonempty I] (h : TraceLaw R F μ U a t) (ht : 0 < t)
    (hp : Promise G R F d) (hx : (weight x:ℝ) ≤ fraction t*Fintype.card I) :
    mean μ (fun ω => hit (¬shared R F d (a ω) (mute (heavy μ U t) x))) ≤ 5/6 := by
  let y := mute (heavy μ U t) x
  let err (x : Bits I) (ω : Ω) := hit (Agrees (U ω) x ∧ ¬Success (R x) F (a ω))
  let diff (ω : Ω) := hit (¬Agrees (U ω) y)
  have he (ω : Ω) : hit (¬shared R F d (a ω) y) ≤ err ArcSample.blank ω + err y ω + diff ω := by
    have hb : Agrees (U ω) ArcSample.blank := fun _ _ => rfl
    by_cases hk : d ∈ F (a ω)
    · by_cases ha : Agrees (U ω) y
      · simp [shared,hk,err,hb,alone_success hp.zero,ha,diff]
      by_cases hh : Success (R y) F (a ω) <;>
        simp [shared,hk,err,hb,alone_success hp.zero,ha,diff,hh]
    have hh := hit_nonneg (Agrees (U ω) y ∧ ¬Success (R y) F (a ω))
    have hh' := hit_nonneg (¬Agrees (U ω) y)
    simp only [shared,hk,false_and,not_false_eq_true,hit_true,err,hb,alone_success hp.zero,
      true_and,diff]
    linarith
  apply (mean_support (g := fun ω => err ArcSample.blank ω + err y ω + diff ω)
    h.law (fun ω _ => he ω)).trans
  rw [mean_add,mean_add]
  exact (add_le_add (add_le_add (h.error _) (h.error _))
    (h.encounter_le ht hx)).trans (by norm_num)

theorem TraceLaw.reduce [Nonempty I] (h : TraceLaw R F μ U a t) (ht : 0 < t)
    (hp : Promise G R F d) :
    ∃ B : Finset K, B.card ≤ 4*(Fintype.card I+1) ∧ (∀ k ∈ B, d ∈ F k) ∧
      ∀ x, (weight x:ℝ) ≤ fraction t*Fintype.card I →
        ∃ k ∈ B, Success (R (mute (heavy μ U t) x)) F k := by
  let S := univ.filter (fun x : Bits I => (weight x:ℝ) ≤ fraction t*Fintype.card I)
  let P (x : Bits I) (ω : Ω) := shared R F d (a ω) (mute (heavy μ U t) x)
  have hc : S.card ≤ 2^Fintype.card I := by
    simpa [Bits] using card_le_univ S
  obtain ⟨f,hf⟩ := finite_cover h.law S P hc (fun _ hx => h.stable ht hp (mem_filter.mp hx).2)
  refine ⟨(univ.image (fun i => a (f i))).filter fun k => d ∈ F k,
    (card_filter_le _ _).trans (card_image_le.trans (by simp)),
    fun _ hk => (mem_filter.mp hk).2,?_⟩
  intro x hx
  obtain ⟨i,hi,hu⟩ := hf x (mem_filter.mpr ⟨mem_univ _,hx⟩)
  exact ⟨_,mem_filter.mpr ⟨mem_image.mpr ⟨i,mem_univ _,rfl⟩,hi⟩,hu⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.SelectiveBank
