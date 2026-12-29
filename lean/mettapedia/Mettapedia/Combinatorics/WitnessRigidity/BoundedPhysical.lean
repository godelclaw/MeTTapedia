import Mettapedia.Combinatorics.WitnessRigidity.WitnessCutSupply
import Mettapedia.Combinatorics.WitnessRigidity.BoundedFamily

/-!
# A valid physical list for encodings with many positive witnesses
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BoundedSelection
open Finset CrossRead Isolation LabelCover PrefixFormula PrefixFormula.Form ProbeProjection ProbeProjection.Rows WitnessCut AdviceChannel FiniteCoupling RereadGap
open scoped Classical

noncomputable section

variable {M B a d s j m : ℕ}


variable {Z : Type*} [Fintype Z] {n l b P : ℕ}

abbrev ListIndex (B d n P : ℕ) := Tests B d ⊕ Menu n P

def Obstruction (e : Tag (Fin n) ↪ Bits Z) (b P B d a m l : ℕ) :=
  Fintype.card (ListIndex B d n P) = (d+2)*B + validityCost n P ∧
  ∃ L : ListIndex B d n P → Finset (Bits (Fin n)), Valid (sat e b) L ∧
    ∀ {I : Type} [Fintype I] [Nonempty I] {G : I → I → Prop}
      {side : I → Bool} {paint : I × I → SkipHosts.Dye} {s : ℕ},
      Balanced G side paint s → 0 < s → expense*l < Fintype.card I →
      ∀ {f : Scheme (Fin n) I} {r : ℕ},
        f.size ≤ b → Narrow r f ∅ →
        let R (x : Bits I) := sat e b ((f.map (value x)).code e b)
        Few (SkipLaw.Legal G) R a →
        ∀ δ, Separates (fun x => Success (R x) L) δ (SkipLaw.Legal G) (Allowed G) →
        50*s+1 ≤ expense * (r + (l+m))

theorem obstruction (e : Tag (Fin n) ↪ Bits Z) (hp : b * (Fintype.card Z + 1) ≤ P)
    (hb : 0 < B) (hm : 0 < m) (hM : 2^n ≤ B*m) (ha : a ≤ B)
    (h : Enough (2^n) B a d) (hl : (d+2)*B ≤ 2^l) :
    Obstruction e b P B d a m l := by
  have he : Fintype.card (Bits (Fin n)) = 2^n := by simp [Bits]
  obtain ⟨F,hF,hc,_⟩ := family (Bits (Fin n)) hb hm (by rwa [he]) ha (by rwa [he])
  have ht : Fintype.card (Tests B d) = (d+2)*B := by simp [Tests]
  obtain ⟨hk,L,hL,hw⟩ := supply e hp F hF hc (ht.le.trans hl)
  refine ⟨hk.trans (by rw [ht]),L,hL,?_⟩
  intro I _ _ G side paint s hg hs hv f r hf hr R hR δ hd
  exact hw hg hs hv (physical e hf) hr hR δ hd

theorem quartic {q : ℕ} (e : Tag (Fin n) ↪ Bits Z)
    (hp : b * (Fintype.card Z + 1) ≤ P) (hq : 0 < q)
    (he : 2^n = q^4) (ha : 32*a ≤ q^2) (hl : 4*q^3 ≤ 2^l) :
    Obstruction e b P (q^3) 2 a q l := by
  have hc : 2^n ≤ q^3*q := by rw [he];exact le_of_eq (pow_succ q 3)
  have ht : a ≤ q^3 := (by omega : a ≤ q^2).trans (Nat.pow_le_pow_right hq (by decide))
  refine obstruction e hp (by positivity) hq hc ht (Enough.of_capacity hc ?_) hl
  rw [← mul_pow]
  apply Nat.pow_le_pow_left
  exact le_trans (le_of_eq (by ring : 16*q*(2*a) = q*(32*a)))
    ((Nat.mul_le_mul_left q ha).trans_eq (by ring))

end

end Mettapedia.Combinatorics.WitnessRigidity.BoundedSelection
