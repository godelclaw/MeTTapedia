import Mettapedia.Combinatorics.WitnessRigidity.SelectiveBankBridge

/-!
# Three witness labels for the independent set gap
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Alphabet
open Finset CrossRead SkipLaw RereadGap FiniteCoupling Isolation CrossMass Concentration PromiseDepth Real SkipSparse SkipLoad SkipTrace SelectiveBank
open scoped Classical

noncomputable section

variable {I W K Ω : Type*} [Fintype I] [Fintype Ω] {G : I → I → Prop}
variable {R : Bits I → W → Prop} {d : W} {F : K → Finset W} {x : Bits I}
variable {μ : Ω → ℝ} {a : Ω → K} {U : Ω → Finset I} {t : ℝ} {s : ℕ}

abbrev Letter := Option Bool

/-- The extra labels report an edge and a conflict count over budget. -/
def relation (G : I → I → Prop) (x : Bits I) : Letter → Prop
  | none => True
  | some false => ¬ Legal G x
  | some true => ¬ Allowed G x

def listOfSets : Letter → Finset Letter
  | none => {none,some true}
  | some b => {some b}

theorem size_three : Fintype.card Letter = 3 := by decide

theorem single {P : Letter → Prop} {b : Bool} :
    Success P listOfSets (some b) ↔ P (some b) := by
  constructor
  · rintro ⟨y,⟨hy,hf⟩,_⟩
    rwa [← show y = some b from mem_singleton.mp hf]
  exact fun h => ⟨_,⟨h,mem_singleton_self _⟩,fun _ hy => mem_singleton.mp hy.2⟩

theorem first {P : Letter → Prop} (hp : P none) :
    Success P listOfSets none ↔ ¬P (some true) := by
  rw [shared_success hp (by simp [listOfSets])]
  simp [listOfSets]

theorem universal (P : Letter → Prop) (h : ∃ y, P y) : ∃ k, Success P listOfSets k := by
  by_cases hh : ∃ b, P (some b)
  · obtain ⟨b,hb⟩ := hh
    exact ⟨_,single.mpr hb⟩
  push Not at hh
  obtain ⟨_|b,hb⟩ := h
  · exact ⟨_,(first hb).mpr (hh true)⟩
  exact False.elim (hh b hb)

theorem legal (h : Legal G x) : Alone (relation G x) none := by
  rintro (_|b)
  · simp [relation]
  cases b <;> simp [relation,h,ArcSample.legal_allowed h]

theorem normal :
    Success (relation G x) listOfSets none ↔ Allowed G x := by
  rw [first (show relation G x none by trivial)]
  simp [relation]

theorem promise (G : I → I → Prop) : Promise G (relation G) listOfSets none := by
  refine ⟨fun _ => trivial,legal (ArcSample.blank_legal _),?_⟩
  rintro x (_|b) h hk
  · exact normal.mp hk
  simp [listOfSets] at h

theorem one_index : SelectiveBank.positives none listOfSets = {none} := by
  ext k
  cases k <;> simp [listOfSets]

end

end Mettapedia.Combinatorics.WitnessRigidity.Alphabet
