import Mettapedia.Combinatorics.WitnessRigidity.AlphabetSampler

/-!
# Per-input access laws and their consequences for pairs of words
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Alphabet
open Finset CrossRead SkipLaw RereadGap FiniteCoupling Isolation CrossMass Concentration PromiseDepth Real SkipSparse SkipLoad SkipTrace SelectiveBank
open scoped Classical

noncomputable section

variable {I W K : Type} {Ω : Type*} [Fintype I] [Fintype Ω] {G : I → I → Prop}
variable {R : Bits I → W → Prop} {d : W} {F : K → Finset W} {x : Bits I}
variable {μ : Ω → ℝ} {a : Ω → K} {U : Ω → Finset I} {t : ℝ} {s : ℕ}

variable {f : Ω → Bits I → K} {q : Ω → Bits I → Finset I}
variable {u : ℝ} {y : Bits I}

/-- A fixed seed specifies an answer and a certificate of that answer
at each word. These can be the addresses read along an adaptive path. -/
structure Reads (R : Bits I → W → Prop) (F : K → Finset W)
    (μ : Ω → ℝ) (q : Ω → Bits I → Finset I) (f : Ω → Bits I → K) : Prop where
  law : Distribution μ
  replay : ∀ ω x y, (∀ i ∈ q ω x, x i = y i) → f ω x = f ω y
  error : ∀ x, mean μ (fun ω => hit (¬Success (R x) F (f ω x))) ≤ 1/3

def priceAt (μ : Ω → ℝ) (q : Ω → Bits I → Finset I) (x : Bits I) :=
  mean μ (fun ω => ((q ω x).card:ℝ))

omit [Fintype I] in
theorem Reads.zero (h : Reads R F μ q f) (ht : priceAt μ q ArcSample.blank ≤ t) :
    TraceLaw R F μ (fun ω => q ω ArcSample.blank) (fun ω => f ω ArcSample.blank) t := by
  apply TraceLaw.of_paths (f := f) h.law ht _ h.error
  intro ω y ha
  exact h.replay ω _ y (fun i hi => (ha i hi).symm)

omit [Fintype I] in
theorem Reads.pair (h : Reads R F μ q f) {S : Finset I} (he : ∀ j, j ∉ S → x j = y j)
    (hs : ∀ k, Success (R x) F k → ¬Success (R y) F k) :
    1/3 ≤ ∑ i ∈ S, exposure μ (fun ω => q ω x) i := by
  let err (x : Bits I) (ω : Ω) := hit (¬Success (R x) F (f ω x))
  let fee (ω : Ω) := ∑ i ∈ S, hit (i ∈ q ω x)
  have he' (ω : Ω) : 1 ≤ err x ω + err y ω + fee ω := by
    have hu := hit_nonneg (¬Success (R x) F (f ω x))
    have hv := hit_nonneg (¬Success (R y) F (f ω y))
    have hw : 0 ≤ fee ω := sum_nonneg fun _ _ => hit_nonneg _
    unfold err
    by_cases hi : ∃ i ∈ S, i ∈ q ω x
    · obtain ⟨i,hi,hx⟩ := hi
      have hh := single_le_sum (f := fun i => hit (i ∈ q ω x)) (fun _ _ => hit_nonneg _) hi
      rw [hit_true hx] at hh
      exact hh.trans (le_add_of_nonneg_left (add_nonneg hu hv))
    by_cases hx : Success (R x) F (f ω x)
    · have hy := hs _ hx
      rw [h.replay ω x y (fun j hj => he j (fun he => hi ⟨j,he,hj⟩))] at hy
      rw [hit_true hy]
      linarith
    rw [hit_true hx]
    linarith
  have hh := mean_support (f := fun _ => 1)
    (g := fun ω => err x ω + err y ω + fee ω) h.law (fun ω _ => he' ω)
  rw [mean_const h.law,mean_add,mean_add] at hh
  have hx : mean μ (err x) ≤ 1/3 := h.error _
  have hy : mean μ (err y) ≤ 1/3 := h.error _
  unfold exposure
  rw [← mean_sum]
  change 1/3 ≤ mean μ fee
  linarith

end

end Mettapedia.Combinatorics.WitnessRigidity.Alphabet
