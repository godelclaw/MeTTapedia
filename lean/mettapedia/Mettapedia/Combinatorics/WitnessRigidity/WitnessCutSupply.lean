import Mettapedia.Combinatorics.WitnessRigidity.IsolationSmallSets
import Mettapedia.Combinatorics.WitnessRigidity.WitnessCutPromiseBound

/-!
# From any bounded selective family to a valid list forcing large formula boundaries
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.WitnessCut
open Finset CrossRead ProbeProjection Isolation SkipLaw SkipEdge SkipTrace SkipSparse SkipLoad PrefixFormula PrefixFormula.Form ProbeProjection.Rows FiniteCoupling RereadGap
open scoped Classical

noncomputable section

variable {I Y K : Type*} {U B Z : Finset I} {x z : Bits I} {a b : Scheme Y I}
variable {r t s n : ℕ}

variable {p q : Panel I Y} {y : Finset I → Bits I} {w : Bits Y}

variable {C : Type*} [Fintype I] {G : I → I → Prop} {side : I → Bool}
variable {paint : I × I → C} {R : Bits I → Bits Y → Prop}
variable {F : K → Finset (Bits Y)} {d : Bits Y} {yes : K → Prop} {k : K}


variable {m l b : ℕ}

def Few (P : Bits I → Prop) (R : Bits I → Y → Prop) (t : ℕ) :=
  ∀ x, P x → ∃ S : Finset Y, S.Nonempty ∧ S.card ≤ t ∧ ∀ w, R x w ↔ w ∈ S

omit [Fintype I] in
theorem Few.supplied {P : Bits I → Prop} (hp : Few P R t) (hf : IsolatesSmall F t) :
    ∀ x, P x → ∃ k, Success (R x) F k := by
  intro x hx
  obtain ⟨S,hS,ht,h⟩ := hp x hx
  obtain ⟨k,hk⟩ := hf S hS ht
  exact ⟨k,(success_congr (fun w _ => h w)).mpr (success_card.mpr hk)⟩

theorem extended [Fintype K] [Nonempty I] {J : Type*} {H : J → Finset (Bits Y)}
    {δ : K ⊕ J → Prop} (hg : Balanced G side paint s) (hs : 0 < s)
    (ht : Tracks R a ∅) (hn : Narrow r a ∅)
    (hd : Separates (fun x => Success (R x) (Sum.elim F H)) δ (Legal G) (Allowed G))
    (hv : Few (Legal G) R t) (hf : IsolatesSmall F t)
    (hm : ∀ k, (F k).card ≤ m) (hl : Fintype.card K ≤ 2^l)
    (hb : expense*l < Fintype.card I) :
    50*s+1 ≤ expense * (r + (l+m)) := by
  apply subfamily_linear hg hs ht hn _ (hv.supplied hf) hm hl hb
  intro x z k hx hk hz
  exact (hd z (.inl k) hz).2 ((hd x (.inl k) hk).1 hx)

open AdviceChannel

theorem supply [Fintype K] {Z : Type*} [Fintype Z] {B : ℕ} (e : Tag (Fin n) ↪ Bits Z)
    (hb : b * (Fintype.card Z + 1) ≤ B)
    (F : K → Finset (Bits (Fin n))) (hf : IsolatesSmall F t)
    (hm : ∀ k, (F k).card ≤ m) (hl : Fintype.card K ≤ 2^l) :
    Fintype.card (K ⊕ Menu n B) = Fintype.card K + validityCost n B ∧
    ∃ L : K ⊕ Menu n B → Finset (Bits (Fin n)), Valid (sat e b) L ∧
      ∀ {I : Type} [Fintype I] [Nonempty I] {G : I → I → Prop}
        {side : I → Bool} {paint : I × I → SkipHosts.Dye} {s : ℕ},
        Balanced G side paint s → 0 < s → expense*l < Fintype.card I →
        ∀ {a : Scheme (Fin n) I} {r : ℕ} {R : Bits I → Bits (Fin n) → Prop},
          Tracks R a ∅ → Narrow r a ∅ → Few (Legal G) R t →
          ∀ δ, Separates (fun x => Success (R x) L) δ (Legal G) (Allowed G) →
          50*s+1 ≤ expense * (r + (l+m)) := by
  have hx : Fintype.card (Bits (Address b Z)) ≤ 2^B := by
    simpa [Bits,Address,Fintype.card_option] using (Nat.pow_le_pow_right (by decide : 0 < 2) hb)
  have he := Isolation.universal hx (sat e b)
  rw [Fintype.card_fin] at he
  obtain ⟨H,_,hh⟩ := he
  refine ⟨by simp [Menu,validityCost],Sum.elim F H,extend_valid hh F,?_⟩
  intro I _ _ G side paint s hg hs hx a r R ht hn hv δ hd
  exact extended hg hs ht hn hd hv hf hm hl hx

end

end Mettapedia.Combinatorics.WitnessRigidity.WitnessCut
