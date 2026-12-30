import Mettapedia.Combinatorics.WitnessRigidity.AlphabetVariable

/-!
# Two labels with a cheap blank input and an expensive adaptive fallback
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

open ArcSample (blank)

def twoLabels (G : I → I → Prop) (x : Bits I) : Bool → Prop
  | false => True
  | true => ¬ Allowed G x

def pairList : Bool → Finset Bool
  | false => {false,true}
  | true => {true}

theorem pairUniversal (P : Bool → Prop) (h : ∃ b, P b) :
    ∃ k, Success P pairList k := by
  by_cases hh : P true
  · exact ⟨true,true,⟨hh,by simp [pairList]⟩,fun _ hy => mem_singleton.mp hy.2⟩
  have he (b) (hb : P b) : b = false := by cases b <;> simp_all
  obtain ⟨b,hb⟩ := h
  exact ⟨false,b,⟨hb,by simp [pairList,he b hb]⟩,
    fun z hz => (he z hz.1).trans (he b hb).symm⟩

theorem pair_false : Success (twoLabels G x) pairList false ↔ Allowed G x := by
  rw [shared_success (d := false) (by trivial) (by simp [pairList])]
  simp [pairList,twoLabels]

theorem pair_true (hx : ¬ Allowed G x) : Success (twoLabels G x) pairList true :=
  ⟨true,⟨hx,by simp [pairList]⟩,fun _ hy => mem_singleton.mp hy.2⟩

theorem pairPromise (G : I → I → Prop) : Promise G (twoLabels G) pairList false := by
  refine ⟨fun _ => trivial,?_,?_⟩
  · intro b
    cases b <;> simp [twoLabels,ArcSample.legal_allowed (ArcSample.blank_legal _)]
  rintro x (_|_) h he
  · exact pair_false.mp he
  simp [pairList] at h

def rescan (ω : Die G) (x : Bits I) :=
  if answer ω x = none then false else decide (¬Allowed G x)

theorem rescan_success {ω : Die G} (h : Success (relation G x) listOfSets (answer ω x)) :
    Success (twoLabels G x) pairList (rescan ω x) := by
  unfold rescan
  split
  · next he =>
    rw [he] at h
    exact pair_false.mpr (normal.mp h)
  by_cases hx : Allowed G x
  · simpa only [hx,not_true_eq_false,decide_false] using pair_false.mpr hx
  simpa only [hx,not_false_eq_true,decide_true] using pair_true hx

theorem cheap_blank (hd : 0 < (arcs G).card) (hg : (arcs G).card ≤ 100 * Fintype.card I) :
    ∃ q, Reads (twoLabels G) pairList (uniformCoin (Die G)) q rescan ∧
      ∀ ω, (q ω blank).card ≤ 300 := by
  obtain ⟨B,hb,h⟩ := sampler hd hg
  let q (ω : Die G) (x : Bits I) := if answer ω x = none then B ω else univ
  refine ⟨q,⟨h.law,?_,?_⟩,fun ω => by simpa [q,answer_blank] using hb ω⟩
  · intro ω x y he
    by_cases ha : answer ω x = none
    · have hu := h.replay ω x y (fun i hi => he i (by simp [q,ha,hi]))
      simp [rescan,ha,← hu]
    have hu : x = y := funext fun i => he i (by simp [q,ha])
    rw [hu]
  intro x
  refine le_trans (mean_support h.law ?_) (h.error x)
  intro ω _
  by_cases hx : Success (relation G x) listOfSets (answer ω x)
  · rw [hit_false (not_not.mpr (rescan_success hx))]
    exact hit_nonneg _
  rw [hit_true hx]
  unfold hit
  split <;> norm_num

end

end Mettapedia.Combinatorics.WitnessRigidity.Alphabet
