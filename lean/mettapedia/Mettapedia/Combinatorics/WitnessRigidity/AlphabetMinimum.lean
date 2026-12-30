import Mettapedia.Combinatorics.WitnessRigidity.AlphabetTwo
import Mettapedia.Combinatorics.WitnessRigidity.AlphabetExtensions
import Mettapedia.Combinatorics.WitnessRigidity.AlphabetRescan

/-!
# The exact minimum number of abstract labels at bounded access cost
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

/-- The list is valid on every nonempty subset of labels. -/
def Feasible (G : I → I → Prop) (b : ℕ) (u : ℝ) :=
  ∃ (W K Ω : Type) (_ : Fintype W) (_ : Fintype K) (_ : Fintype Ω)
    (R : Bits I → W → Prop) (F : K → Finset W) (d : W)
    (μ : Ω → ℝ) (q : Ω → Bits I → Finset I) (f : Ω → Bits I → K),
    Fintype.card W ≤ b ∧ (∀ P, (∃ w, P w) → ∃ k, Success P F k) ∧
    Promise G R F d ∧ (∀ x, Legal G x → Alone (R x) d) ∧
    Reads R F μ q f ∧ ∀ x, priceAt μ q x ≤ u

theorem minimum [Nonempty I] (hg : Sparse G s)
    (hd : 99 * Fintype.card I ≤ (arcs G).card)
    (hu : 300 ≤ u) (hv : 2400*u < 393*Fintype.card I) (b : ℕ) :
    Feasible G b u ↔ 3 ≤ b := by
  constructor
  · rintro ⟨W,K,Ω,_,_,_,R,F,d,μ,q,f,hw,_,hp,_,h,hc⟩
    by_contra! hsmall
    obtain ⟨x,hx⟩ := h.two hg hd hp (by omega)
    linarith only [hv,hx,hc x]
  intro hb
  have hh : 0 < (arcs G).card := by have := Fintype.card_pos (α := I);omega
  obtain ⟨B,hb',h⟩ := sampler hh (arc_limit hg.degree)
  refine ⟨Letter,Letter,Die G,inferInstance,inferInstance,inferInstance,
    relation G,listOfSets,none,uniformCoin _,fun ω _ => B ω,answer,
    size_three.le.trans hb,universal,promise _,fun _ => legal,h,?_⟩
  intro x
  exact le_trans (mean_le h.law (fun ω _ => show ((B ω).card:ℝ) ≤ 300 by
    exact_mod_cast hb' ω)) hu

theorem outside_signed (hg : Sparse G s)
    (hd : 99 * Fintype.card I ≤ (arcs G).card) (hn : 3 ≤ Fintype.card I) :
    ¬Signed (relation G) := by
  have he (V : Finset I) (hv : V.card ≤ 1) : relation G (ArcSample.rest V) (some true) := by
    change ¬ArcSample.Covers G V
    intro h
    have := h.lower hg
    omega
  intro hs
  obtain ⟨S,u,hu⟩ := hs (some true) ⟨_,he ∅ (by simp)⟩
  have hh : relation G blank (some true) := by
    apply (hu _).mpr
    intro i hi
    have hw := (hu _).mp (he {i} (by simp)) i hi
    simpa [blank,ArcSample.rest] using hw
  exact hh (ArcSample.legal_allowed (ArcSample.blank_legal _))

end

end Mettapedia.Combinatorics.WitnessRigidity.Alphabet
