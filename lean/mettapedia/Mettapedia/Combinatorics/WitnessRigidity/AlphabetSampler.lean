import Mettapedia.Combinatorics.WitnessRigidity.AlphabetThree

/-!
# Compress sampled violations to one shared label
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Alphabet
open Finset CrossRead SkipLaw RereadGap FiniteCoupling Isolation CrossMass Concentration PromiseDepth Real SkipSparse SkipLoad SkipTrace SelectiveBank ProbeProjection
open scoped Classical

noncomputable section

variable {I W K Ω : Type*} [Fintype I] [Fintype Ω] {G : I → I → Prop}
variable {R : Bits I → W → Prop} {d : W} {F : K → Finset W} {x : Bits I}
variable {μ : Ω → ℝ} {a : Ω → K} {U : Ω → Finset I} {t : ℝ} {s : ℕ}

open ArcSample (Draws scan blank)

def collapse : ArcSample.Index G Empty → Letter
  | none => none
  | some _ => some false

def answer (w : Draws G 150) (x : Bits I) :=
  collapse (ArcSample.output Empty x (scan w))

def extra (I : Type*) : Empty → Finset (Bits I) := Empty.elim

theorem preserves {k : ArcSample.Index G Empty}
    (h : Success (ArcSample.solution G x) (ArcSample.columns G (extra I)) k) :
    Success (relation G x) listOfSets (collapse k) := by
  match k with
  | none => exact normal.mpr (ArcSample.positive.mp h)
  | some (.inr i) => cases i
  | some (.inl e) =>
    apply single.mpr
    change ¬ Legal G x
    obtain ⟨he,hi,hj⟩ := conflict.mp ((ArcSample.sample e).mp h)
    exact fun hl => hl he hi hj

theorem cost (w : Draws G 150) :
    ∃ S : Finset I, S.card ≤ 300 ∧ Wiring.Local (answer w) S := by
  obtain ⟨S,hs,hh⟩ := ArcSample.output_leaves Empty (scan w)
  exact ⟨S,by simpa only [scan,List.length_ofFn] using hs,
    fun x y he => congrArg collapse (hh x y he)⟩

theorem error (hg : (arcs G).card ≤ 100 * Fintype.card I) (x : Bits I) :
    3 * (univ.filter fun w : Draws G 150 =>
      ¬Success (relation G x) listOfSets (answer w x)).card ≤ Fintype.card (Draws G 150) := by
  apply le_trans _ (ArcSample.bounded hg (extra I) x)
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro w hw
  exact mem_filter.mpr ⟨mem_univ _,fun h => (mem_filter.mp hw).2 (preserves h)⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.Alphabet
