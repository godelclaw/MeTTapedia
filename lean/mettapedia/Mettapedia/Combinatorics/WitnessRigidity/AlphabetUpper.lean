import Mettapedia.Combinatorics.WitnessRigidity.AlphabetPure

/-!
# A nonadaptive sampler with three labels and one possible blank answer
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

open ArcSample (Draws scan blank)

abbrev Die (G : I → I → Prop) := Draws G 150

theorem coins (hd : 0 < (arcs G).card) : 0 < Fintype.card (Die G) := by
  unfold Die
  rw [ArcSample.draws_card]
  exact pow_pos hd _

theorem sampler (hd : 0 < (arcs G).card) (hg : (arcs G).card ≤ 100 * Fintype.card I) :
    ∃ B : Die G → Finset I, (∀ ω, (B ω).card ≤ 300) ∧
      Reads (relation G) listOfSets (uniformCoin (Die G)) (fun ω _ => B ω) answer := by
  choose B hb hl using (cost (G := G))
  exact ⟨B,hb,coin_law (coins hd),fun ω => hl ω,fun x =>
    error_rate (coins hd) (fun w => ¬Success (relation G x) listOfSets (answer w x))
      (error hg x)⟩

theorem mixed_iff :
    Mixed (relation G) listOfSets (fun k => none ∈ listOfSets k) x ↔
      Allowed G x ∧ ¬Legal G x := by
  constructor
  · rintro ⟨⟨k,hk,hk'⟩,⟨j,hj,hj'⟩⟩
    refine ⟨(promise G).safe x k hk' hk,?_⟩
    intro hl
    exact hj' ((alone_success (legal hl) _ _).mp hj)
  rintro ⟨ha,hl⟩
  exact ⟨⟨none,normal.mpr ha,by simp [listOfSets]⟩,
    ⟨some false,single.mpr hl,by simp [listOfSets]⟩⟩

theorem answer_blank (ω : Die G) : answer ω blank = none := by
  have he := (ArcSample.success_iff (G := G) (F := extra I) blank (scan ω)).mpr
    (Or.inl (ArcSample.legal_allowed (ArcSample.blank_legal _)))
  have ht := (alone_success (legal (ArcSample.blank_legal _)) _ _).mp (preserves he)
  change none ∈ listOfSets (answer ω blank) at ht
  cases h : answer ω blank
  · rfl
  simp [h,listOfSets] at ht

end

end Mettapedia.Combinatorics.WitnessRigidity.Alphabet
