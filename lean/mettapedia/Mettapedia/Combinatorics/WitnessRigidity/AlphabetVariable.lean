import Mettapedia.Combinatorics.WitnessRigidity.AlphabetUpper

/-!
# Two varying labels suffice once the common witness requirement is lifted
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

def variableLabels (G : I → I → Prop) (x : Bits I) : Bool → Prop
  | false => Allowed G x
  | true => ¬ Legal G x

def singletonList (b : Bool) : Finset Bool := {b}

theorem singleton_iff {P : Bool → Prop} {b : Bool} :
    Success P singletonList b ↔ P b := by
  constructor
  · rintro ⟨y,⟨hy,hf⟩,_⟩
    rwa [← show y = b from mem_singleton.mp hf]
  exact fun h => ⟨_,⟨h,mem_singleton_self _⟩,fun _ hy => mem_singleton.mp hy.2⟩

theorem variable_promise {b : Bool} (h : Success (variableLabels G x) singletonList b) :
    (Legal G x → b = false) ∧ (b = false → Allowed G x) := by
  rw [singleton_iff] at h
  cases b
  · exact ⟨fun _ => rfl,fun _ => h⟩
  exact ⟨fun hl => False.elim (h hl),by simp⟩

theorem no_permanent (hy : ¬Allowed G y) : ¬∃ b, ∀ x, variableLabels G x b := by
  rintro ⟨_|_,h⟩
  · exact hy (h y)
  exact h blank (ArcSample.blank_legal _)

theorem recode {k : Letter} (h : Success (relation G x) listOfSets k) :
    Success (variableLabels G x) singletonList k.isSome := by
  rw [singleton_iff]
  cases k
  · exact normal.mp h
  next b =>
    change ¬Legal G x
    intro hl
    have := (alone_success (legal hl) _ _).mp h
    simp [listOfSets] at this

theorem variable_upper (hd : 0 < (arcs G).card) (hg : (arcs G).card ≤ 100 * Fintype.card I) :
    ∃ B : Die G → Finset I, (∀ ω, (B ω).card ≤ 300) ∧
      Reads (variableLabels G) singletonList (uniformCoin (Die G)) (fun ω _ => B ω)
        (fun ω x => (answer ω x).isSome) := by
  obtain ⟨B,hb,h⟩ := sampler hd hg
  refine ⟨B,hb,h.law,fun ω x y he => congrArg Option.isSome (h.replay ω x y he),?_⟩
  intro x
  refine le_trans (mean_support h.law ?_) (h.error x)
  intro ω _
  by_cases hx : Success (relation G x) listOfSets (answer ω x)
  · rw [hit_false (not_not.mpr (recode hx))]
    exact hit_nonneg _
  rw [hit_true hx]
  unfold hit
  split <;> norm_num

end

end Mettapedia.Combinatorics.WitnessRigidity.Alphabet
