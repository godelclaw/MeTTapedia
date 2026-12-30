import Mettapedia.Combinatorics.WitnessRigidity.AlphabetPure

/-!
# Access forces a boundary of sign ambiguity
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

variable {P : K → Prop} {S V : Finset I}

def fee (μ : Ω → ℝ) (q : Ω → Bits I → Finset I) (S : Finset I) (i : I) :=
  exposure μ (fun ω => q ω (mark S)) i

/-- All the displayed extensions start at the very same base word. -/
structure Boundary (R : Bits I → W → Prop) (F : K → Finset W)
    (P : K → Prop) (μ : Ω → ℝ) (q : Ω → Bits I → Finset I) (S : Finset I) : Prop where
  size : 393 * Fintype.card I ≤ 800 * (univ \ S).card
  base : Pure R F P (mark S)
  mixed : ∀ V : Finset I, V.Nonempty → Disjoint S V →
    ∑ i ∈ V, fee μ q S i < 1/3 → Mixed R F P (mark (S ∪ V))

theorem Reads.boundary (h : Reads R F μ q f)
    (hg : Sparse G s) (hd : 99 * Fintype.card I ≤ (arcs G).card)
    (hb : Pure R F P ArcSample.blank)
    (ha : ∀ x k, Success (R x) F k → P k → Allowed G x) :
    ∃ S, Boundary R F P μ q S := by
  obtain ⟨S,hp,hm⟩ := maximal hb
  obtain ⟨k,hk⟩ := h.some (mark S)
  have he : ArcSample.Covers G (univ \ S) := by
    unfold ArcSample.Covers
    rw [show ArcSample.rest (univ \ S) = mark S by ext i;simp [mark,ArcSample.rest]]
    exact ha _ _ hk (hp _ hk)
  have := he.lower hg
  exact ⟨S,by omega,hp,fun _ hv hu hl => h.mixed hp hm hv hu hl⟩

omit [Fintype I] in
theorem fee_nonneg (h : Distribution μ) (q : Ω → Bits I → Finset I) (S : Finset I) (i : I) :
    0 ≤ fee μ q S i := sum_nonneg fun ω _ => mul_nonneg (h.pos ω) (hit_nonneg _)

theorem fee_bound (h : Distribution μ) (q : Ω → Bits I → Finset I) (S V : Finset I) :
    ∑ i ∈ V, fee μ q S i ≤ priceAt μ q (mark S) := by
  apply le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ V)
    (fun i _ _ => fee_nonneg h q S i))
  exact (exposure_total μ (fun ω => q ω (mark S))).le

def uniqueNeighbors (R : Bits I → W → Prop) (F : K → Finset W) (P : K → Prop)
    (S : Finset I) :=
  (univ \ S).filter fun i => ¬Mixed R F P (mark (S ∪ {i}))

theorem Boundary.few (h : Boundary R F P μ q S) (hμ : Distribution μ) :
    ((uniqueNeighbors R F P S).card:ℝ) ≤ 3 * priceAt μ q (mark S) := by
  have he (i) (hi : i ∈ uniqueNeighbors R F P S) : 1/3 ≤ fee μ q S i := by
    obtain ⟨hi,hm⟩ := mem_filter.mp hi
    exact le_of_not_gt fun hl => hm (h.mixed {i} (singleton_nonempty i)
      (by simp [(mem_sdiff.mp hi).2]) (by simpa using hl))
  have hl := (sum_le_sum he).trans (fee_bound hμ _ _ _)
  rw [sum_const,nsmul_eq_mul] at hl
  linarith

end

end Mettapedia.Combinatorics.WitnessRigidity.Alphabet
