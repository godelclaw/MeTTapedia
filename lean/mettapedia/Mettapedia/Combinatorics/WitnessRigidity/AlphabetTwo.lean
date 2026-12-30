import Mettapedia.Combinatorics.WitnessRigidity.AlphabetBoundary

/-!
# A linear lower bound with two witnesses and a permanent dummy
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

theorem Reads.unambiguous (h : Reads R F μ q f)
    (hg : Sparse G s) (hd : 99 * Fintype.card I ≤ (arcs G).card)
    (hb : Pure R F P ArcSample.blank)
    (ha : ∀ x k, Success (R x) F k → P k → Allowed G x)
    (hm : ∀ x, ¬Mixed R F P x) :
    ∃ x, 393 * (Fintype.card I:ℝ) ≤ 2400 * priceAt μ q x := by
  obtain ⟨S,hs⟩ := h.boundary hg hd hb ha
  have he : uniqueNeighbors R F P S = univ \ S :=
    filter_true_of_mem (fun i _ => hm _)
  have hc := hs.few h.law
  rw [he] at hc
  have hh : 393*(Fintype.card I:ℝ) ≤ 800*((univ \ S).card:ℝ) := by
    exact_mod_cast hs.size
  exact ⟨mark S,by linarith⟩

theorem three_labels [Fintype W] (hp : Promise G R F d)
    (hy : ¬ Allowed G y) (hx : Mixed R F (fun k => d ∈ F k) x) :
    3 ≤ Fintype.card W := by
  obtain ⟨⟨k,hk,hk'⟩,⟨l,⟨w,⟨hw,hl⟩,_⟩,hl'⟩⟩ := hx
  have hd : w ≠ d := fun he => hl' (he ▸ hl)
  have hu : ¬Success (R y) F k := fun h => hy (hp.safe _ _ hk' h)
  rw [shared_success (hp.common _) hk',not_not] at hu
  obtain ⟨z,hz,hne,_⟩ := hu
  have hw' : w ≠ z := fun he => (shared_success (hp.common _) hk').mp hk
    ⟨w,he.symm ▸ hz,hd,hw⟩
  have he : ({w,z,d} : Finset W).card = 3 := by simp [hw',hd,hne]
  exact he.symm.le.trans (card_le_univ _)

/-- The fiber predicates may be arbitrary and the error guarantee can
be achieved by any finite lottery over certificates. -/
theorem Reads.two [Nonempty I] [Fintype W] (h : Reads R F μ q f)
    (hg : Sparse G s) (hd : 99 * Fintype.card I ≤ (arcs G).card)
    (hp : Promise G R F d) (hw : Fintype.card W ≤ 2) :
    ∃ x, 393 * (Fintype.card I:ℝ) ≤ 2400 * priceAt μ q x := by
  apply h.unambiguous hg hd (P := fun k => d ∈ F k)
    (fun k => (alone_success hp.zero F k).mp) (fun x k hs ha => hp.safe x k ha hs)
  intro x hx
  have hy : ¬Allowed G (ArcSample.rest ∅) := by
    intro hy
    have hh := ArcSample.Covers.lower (show ArcSample.Covers G ∅ from hy) hg
    have := Fintype.card_pos (α := I)
    rw [card_empty] at hh
    omega
  have := three_labels hp hy hx
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.Alphabet
