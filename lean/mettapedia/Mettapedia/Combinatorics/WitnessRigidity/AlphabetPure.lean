import Mettapedia.Combinatorics.WitnessRigidity.AlphabetReads

/-!
# Maximal inputs whose successful answers all have one sign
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

def Pure (R : Bits I → W → Prop) (F : K → Finset W)
    (P : K → Prop) (x : Bits I) :=
  ∀ k, Success (R x) F k → P k

def Mixed (R : Bits I → W → Prop) (F : K → Finset W)
    (P : K → Prop) (x : Bits I) :=
  (∃ k, Success (R x) F k ∧ P k) ∧ (∃ k, Success (R x) F k ∧ ¬P k)

def mark (S : Finset I) : Bits I := fun i => decide (i ∈ S)

omit [Fintype I] in
@[simp] theorem marked (i : I) (S : Finset I) : mark S i = true ↔ i ∈ S := by
  simp [mark]

theorem maximal (hp : Pure R F P ArcSample.blank) :
    ∃ S : Finset I, Pure R F P (mark S) ∧ ∀ V, S ⊂ V → ¬Pure R F P (mark V) := by
  let L := univ.filter (fun S : Finset I => Pure R F P (mark S))
  have hl : L.Nonempty :=
    ⟨∅,mem_filter.mpr ⟨mem_univ _,by rwa [show mark (∅ : Finset I) = ArcSample.blank by
      ext i;simp [mark,ArcSample.blank]]⟩⟩
  obtain ⟨S,hs,hh⟩ := exists_max_image L Finset.card hl
  exact ⟨S,(mem_filter.mp hs).2,fun V hv h =>
    (card_lt_card hv).not_ge (hh V (mem_filter.mpr ⟨mem_univ _,h⟩))⟩

omit [Fintype I] in
theorem Reads.common (h : Reads R F μ q f) (he : ∀ i, i ∉ S → x i = y i)
    (hl : ∑ i ∈ S, exposure μ (fun ω => q ω x) i < 1/3) :
    ∃ k, Success (R x) F k ∧ Success (R y) F k := by
  by_contra! hbad
  exact hl.not_ge (h.pair he hbad)

omit [Fintype I] in
theorem Reads.some (h : Reads R F μ q f) (x : Bits I) :
    ∃ k, Success (R x) F k := by
  obtain ⟨k,hk,_⟩ := h.common (S := ∅) (x := x) (y := x)
    (fun _ _ => rfl) (by simp)
  exact ⟨_,hk⟩

omit [Fintype I] in
theorem Reads.mixed (h : Reads R F μ q f)
    (hp : Pure R F P (mark S)) (hm : ∀ V, S ⊂ V → ¬Pure R F P (mark V))
    (hv : V.Nonempty) (hd : Disjoint S V)
    (hl : ∑ i ∈ V, exposure μ (fun ω => q ω (mark S)) i < 1/3) :
    Mixed R F P (mark (S ∪ V)) := by
  have he (i) (hi : i ∉ V) : mark S i = mark (S ∪ V) i := by simp [mark,hi]
  obtain ⟨k,hk,hs⟩ := h.common he hl
  obtain ⟨i,hi⟩ := hv
  have hh := hm (S ∪ V) ⟨subset_union_left,fun hc =>
    disjoint_left.mp hd (hc (mem_union_right S hi)) hi⟩
  unfold Pure at hh
  push Not at hh
  exact ⟨⟨k,hs,hp k hk⟩,hh⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.Alphabet
