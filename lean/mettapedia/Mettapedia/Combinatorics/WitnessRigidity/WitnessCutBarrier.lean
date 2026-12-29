import Mettapedia.Combinatorics.WitnessRigidity.AdviceNecessary
import Mettapedia.Combinatorics.WitnessRigidity.WitnessCutScheme

/-!
# A valid list forcing large shared boundaries in arbitrary common-witness templates
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.WitnessCut
open Finset CrossRead ProbeProjection Isolation SkipLaw SkipEdge SkipTrace SkipSparse SkipLoad PrefixFormula PrefixFormula.Form ProbeProjection.Rows AdviceChannel
open scoped Classical

noncomputable section

variable {I Y K : Type*} {U B Z : Finset I} {x z : Bits I} {a b : Scheme Y I}
variable {R : Bits I → Bits Y → Prop} {F : K → Finset (Bits Y)}
variable {r n : ℕ}

variable {G : I → I → Prop} {d : Bits Y} {yes : K → Prop} {k : K}
variable {s : ℕ} {side : I → Bool} {paint : I × I → SkipHosts.Dye}
variable [Fintype I] [Nonempty I]

def Encodes (G : I → I → Prop) (F : K → Finset (Bits Y))
    (a : Scheme Y I) (d : Bits Y) :=
  let R (x : Bits I) (y : Bits Y) := evalAt a x y = true
  (∀ x, R x d) ∧ (∀ x, Legal G x → Alone (R x) d) ∧
  ∃ yes, Decodes (fun x => Success (R x) F) yes (Legal G)

theorem Encodes.column (h : Encodes G F a d) (hg : Host G side paint s)
    (hs : 0 < s) (hN : Narrow r a ∅) (hk : d ∈ F k) :
    6*s < r + ((F k).card-1) := by
  obtain ⟨ha,hu,_,hd⟩ := h
  exact formula_bound hg hs (fun _ _ _ _ he => iff_of_eq (congrArg (· = true) he))
    hN hd ha hu hk

theorem Encodes.copies (h : Encodes G F a d) (hg : Host G side paint s)
    (hs : 0 < s) (hk : d ∈ F k) :
    6*s < (Replication.reused a.uses).card + ((F k).card-1) :=
  h.column hg hs (repeated_narrow le_rfl) hk

theorem guard {Z : Type*} [Fintype Z] {b B k m : ℕ} (e : Tag (Fin n) ↪ Bits Z)
    (hb : b * (Fintype.card Z + 1) ≤ B) (hk : validityCost n B ≤ k)
    (hm : 2^n ≤ (k-validityCost n B)*m) :
    Fintype.card (Guarded n B k) = k ∧
    ∃ F : Guarded n B k → Finset (Bits (Fin n)), Valid (sat e b) F ∧
      ∀ {I : Type} [Fintype I] [Nonempty I] {G : I → I → Prop}
        {side : I → Bool} {paint : I × I → SkipHosts.Dye} {s : ℕ},
        Host G side paint s → 0 < s →
        ∀ {a : Scheme (Fin n) I} {d : Bits (Fin n)} {r : ℕ},
          Narrow r a ∅ → Encodes G F a d → 6*s < r + (m-1) := by
  have hx : Fintype.card (Bits (Address b Z)) ≤ 2^B := by
    simpa [Bits,Address,Fintype.card_option] using (Nat.pow_le_pow_right (by decide : 0 < 2) hb)
  have he := Isolation.universal hx (sat e b)
  rw [Fintype.card_fin] at he
  obtain ⟨H,_,hh⟩ := he
  have hr : Fintype.card (Bits (Fin n)) ≤ Fintype.card (Fin (k - validityCost n B))*m := by
    simpa [Bits] using hm
  obtain ⟨F,hF⟩ := partition hr
  refine ⟨?_,Sum.elim F H,extend_valid hh F,?_⟩
  · simp only [Guarded,Menu,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    exact Nat.sub_add_cancel hk
  intro I _ _ G side paint s hg hs a d r hN hc
  obtain ⟨j,hj⟩ := hF.1 d
  have hu := hc.column hg hs hN (k := Sum.inl j) (by exact hj)
  change 6*s < r + ((F j).card - 1) at hu
  have := hF.2 j
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.WitnessCut
