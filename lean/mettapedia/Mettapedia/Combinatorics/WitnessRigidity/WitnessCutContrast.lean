import Mettapedia.Combinatorics.WitnessRigidity.Contrast
import Mettapedia.Combinatorics.WitnessRigidity.WitnessCutIncidence

/-!
# Smallest certificates preserving a whole class of positive inputs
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


variable {S T : Finset (Bits Y)} {l h m : ℕ} {A : Bits I → Prop}

open Contrast


omit [Fintype I] in
theorem enough_iff {V : Bits I → Prop}
    (h : ∀ x, A x → Sufficient R V S x) :
    keeps A V R S T ↔ ∀ x, A x → Sufficient R V T x := by
  rw [keeps_iff]
  constructor
  · intro hc x hx z he
    by_contra hn
    exact hn (h x hx z (hc x z hx hn he))
  intro ht x z hx hn he
  exact False.elim (hn (ht x hx z he))

def focus (G : I → I → Prop) (R : Bits I → Bits Y → Prop)
    (F : K → Finset (Bits Y)) (k : K) (x : Bits I) :=
  Legal G x ∧ Success (R x) F k

def needed (G : I → I → Prop) (R : Bits I → Bits Y → Prop)
    (F : K → Finset (Bits Y)) (k : K) :=
  Contrast.core (focus G R F k) (Allowed G) R (F k)

/-- Within the original column, minimize the number of tests needed to
certify every legal success. The reduced set need never isolate. -/
theorem needed_spec
    (hd : Separates (fun x => Success (R x) F) yes (Legal G) (Allowed G)) (k : K) :
    needed G R F k ⊆ F k ∧
    privatePairs (focus G R F k) (Allowed G) R (needed G R F k) ∧
    (∀ x, focus G R F k x → Sufficient R (Allowed G) (needed G R F k) x) ∧
    ∀ T ⊆ F k, (∀ x, focus G R F k x → Sufficient R (Allowed G) T x) →
      (needed G R F k).card ≤ T.card := by
  have he (x) (hx : focus G R F k x) : Sufficient R (Allowed G) (F k) x :=
    fun z hz => (hd z k ((success_congr hz).mp hx.2)).2 ((hd x k hx.2).1 hx.1)
  obtain ⟨hs,hc,hm,hl⟩ := Contrast.spec (focus G R F k) (Allowed G) R (F k)
  exact ⟨hs,hm,(enough_iff he).mp hc,fun T ht h => hl _ ht ((enough_iff he).mpr h)⟩

/-- Different indices may use different positive regions. Every
successful index outside one exceptional set must pay the lower bound. -/
theorem short_columns [Fintype K] (hg : Balanced G side paint s) (hs : 0 < s)
    (ht : Tracks R a ∅) (hn : Narrow r a ∅) (hl : expense*n < Fintype.card I)
    (hd : Separates (fun x => Success (R x) F) yes (Legal G) (Allowed G))
    (hf : Fintype.card K ≤ 2^l) :
    2^n * (seeds G side (fun x => ∃ k, Success (R x) F k ∧
        (needed G R F k).card ≤ h)).card ≤
      2^(sharedBits a s r + (l + cuts a s * h)) * Fintype.card (Word I) := by
  let T (k : K) := if (needed G R F k).card ≤ h then needed G R F k else ∅
  refine density (F := T) hg hs ht hn hl
    (fun k x => Success (R x) F k ∧ (needed G R F k).card ≤ h)
    (fun _ => 1) ?_ Nat.one_pos ?_ ?_
  · rintro k x hx ⟨he,hc⟩
    rw [show T k = needed G R F k from ite_eq_left hc]
    exact (needed_spec hd k).2.2.1 _ ⟨hx,he⟩
  · have hh (k) : (T k).card ≤ h := by
      unfold T
      split
      · assumption
      simp
    simp only [one_mul]
    refine le_trans (sum_le_sum (fun k (_ : k ∈ univ) =>
      Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul_left (cuts a s) (hh k)))) ?_
    rw [sum_const,card_univ,smul_eq_mul,pow_add]
    exact Nat.mul_le_mul_right _ hf
  · rintro x _ ⟨k,hk⟩
    exact le_trans (by rw [ite_eq_left hk]) (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ k))

theorem global_cost [Fintype Y] (hg : Balanced G side paint s) (hs : 0 < s)
    (ht : Tracks R a ∅) (hn : Narrow r a ∅)
    (hd : Separates (fun x => Success (R x) F) yes (Legal G) (Allowed G))
    (hv : ∀ x, Legal G x → ∃ k, Success (R x) F k) :
    Fintype.card I ≤ expense * (sharedBits a s r +
      cuts a s * (Contrast.core (Legal G) (Allowed G) R univ).card) := by
  have he (x) (hx : Legal G x) : Sufficient R (Allowed G) univ x := by
    obtain ⟨k,hk⟩ := hv x hx
    exact fun z hz => (hd z k ((success_congr (fun w _ => hz w (mem_univ _))).mp hk)).2
      ((hd x k hk).1 hx)
  apply sufficient_cost (F := fun _ : Unit => Contrast.core (Legal G) (Allowed G) R univ) hg hs ht hn
  · exact fun x hx => ⟨(),(enough_iff he).mp (Contrast.spec _ _ _ _).2.1 _ hx⟩
  simp

end

end Mettapedia.Combinatorics.WitnessRigidity.WitnessCut
