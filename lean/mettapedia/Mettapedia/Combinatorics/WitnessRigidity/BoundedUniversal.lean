import Mettapedia.Combinatorics.WitnessRigidity.BoundedValid

/-!
# An obstruction with no bound on witness multiplicity
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BoundedSelection
open Finset CrossRead Isolation LabelCover PrefixFormula PrefixFormula.Form ProbeProjection ProbeProjection.Rows WitnessCut AdviceChannel FiniteCoupling RereadGap
open scoped Classical

noncomputable section

variable {M B a d s j m : ℕ}

variable {Y : Type*}

variable {X : Type*} [Fintype X] [Fintype Y]

variable {Z : Type*} [Fintype Z] {n l b P : ℕ}


def Forces {K : Type*} [Fintype K] (e : Tag (Fin n) ↪ Bits Z) (b m : ℕ)
    (F : K → Finset (Bits (Fin n))) :=
  ∀ {I : Type} [Fintype I] [Nonempty I] {G : I → I → Prop}
    {side : I → Bool} {paint : I × I → SkipHosts.Dye} {s l : ℕ},
    Balanced G side paint s → 0 < s → Fintype.card K ≤ 2^l → expense*l < Fintype.card I →
    ∀ {f : Scheme (Fin n) I} {r : ℕ},
      f.size ≤ b → Narrow r f ∅ →
      let R (x : Bits I) := sat e b ((f.map (value x)).code e b)
      (∀ x, SkipLaw.Legal G x → ∃ w, R x w) →
      ∀ δ, Separates (fun x => Success (R x) F) δ (SkipLaw.Legal G) (Allowed G) →
      50*s+1 ≤ expense * (r + (l+m))

omit [Fintype Z] in
theorem forces {K : Type*} [Fintype K] {F : K → Finset (Bits (Fin n))}
    {e : Tag (Fin n) ↪ Bits Z} (h : Valid (sat e b) F)
    (hm : ∀ k, (F k).card ≤ m) : Forces e b m F := by
  intro I _ _ G side paint s l hg hs hl hv f r hf hr R hR δ hd
  refine subfamily_linear hg hs (physical e hf) hr ?_ ?_ hm hl hv
  · intro x z k hx hk hz
    exact (hd z k hz).2 ((hd x k hk).1 hx)
  intro x hx
  exact h _ (hR x hx)

def Full (e : Tag (Fin n) ↪ Bits Z) (b P B d m : ℕ) :=
  Fintype.card (Index B d m P) = (d+2)*B + 8*m*(P+1) ∧
  ∃ F : Index B d m P → Finset (Bits (Fin n)), Valid (sat e b) F ∧
    IsolatesSmall F P ∧ (∀ k, (F k).card ≤ m) ∧ Forces e b m F

theorem full (e : Tag (Fin n) ↪ Bits Z) (hp : b * (Fintype.card Z + 1) ≤ P)
    (hb : 0 < B) (hm : 0 < m) (hM : 2^n ≤ B*m) (ha : P ≤ B)
    (h : Enough (2^n) B P d) : Full e b P B d m := by
  have he : Fintype.card (Bits (Fin n)) = 2^n := by simp [Bits]
  have hx : Fintype.card (Bits (Address b Z)) ≤ 2^P := by
    simpa [Bits,Address,Fintype.card_option] using (Nat.pow_le_pow_right (by decide : 0 < 2) hp)
  obtain ⟨F,hF,ha',hc⟩ := bounded_valid (sat e b) hx hb hm (by rwa [he]) ha (by rwa [he])
  exact ⟨index_size _ _ _ _,F,hF,ha',hc,forces hF hc⟩

theorem full_quartic {q : ℕ} (e : Tag (Fin n) ↪ Bits Z)
    (hp : b * (Fintype.card Z + 1) ≤ P) (hq : 0 < q)
    (he : 2^n = q^4) (ha : 32*P ≤ q^2) :
    Full e b P (q^3) 2 q := by
  have hc : 2^n ≤ q^3*q := by rw [he];exact le_of_eq (pow_succ q 3)
  have ht : P ≤ q^3 := (by omega : P ≤ q^2).trans (Nat.pow_le_pow_right hq (by decide))
  refine full e hp (by positivity) hq hc ht (Enough.of_capacity hc ?_)
  rw [← mul_pow]
  apply Nat.pow_le_pow_left
  exact le_trans (le_of_eq (by ring : 16*q*(2*P) = q*(32*P)))
    ((Nat.mul_le_mul_left q ha).trans_eq (by ring))

theorem full_quintic {q : ℕ} (e : Tag (Fin n) ↪ Bits Z)
    (hp : b * (Fintype.card Z + 1) ≤ P) (hq : 0 < q)
    (he : 2^n = q^5) (ha : 512*P ≤ q^2) :
    Full e b P (q^4) 1 q := by
  have hc : 2^n ≤ q^4*q := by rw [he];exact le_of_eq (pow_succ q 4)
  have ht : P ≤ q^4 := (by omega : P ≤ q^2).trans (Nat.pow_le_pow_right hq (by decide))
  exact full e hp (by positivity) hq hc ht (by rw [he];exact quintic_enough ha)

end

end Mettapedia.Combinatorics.WitnessRigidity.BoundedSelection
