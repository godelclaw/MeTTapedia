import Mettapedia.Combinatorics.WitnessRigidity.AdviceUniform
import Mettapedia.Combinatorics.WitnessRigidity.WitnessCutAdaptive

/-!
# A common distribution for all sound adaptive controllers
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

variable {D : ℕ} {u : QueryTree (Bits Y) Bool Bool D}

open Eluder

open CrossMass AdviceChannel

variable {Ω : Type*} [Fintype Ω] {J : Ω → Bits I → ℝ} {E : Ω → Bits I → Prop}

def sampleLaw (G : I → I → Prop) (side : I → Bool) :=
  observe (flat (Word I)) (draw G side)

theorem sample_dist (G : I → I → Prop) (side : I → Bool) :
    Distribution (sampleLaw G side) :=
  observed (flat_law _) _

theorem sample_legal (hg : Balanced G side paint s)
    (hx : sampleLaw G side x ≠ 0) : Legal G x := by
  obtain ⟨u,_,rfl⟩ := observed_support (flat_law _) hx
  exact legal_draw hg.sym hg.across _

theorem sample_bulk (G : I → I → Prop) (side : I → Bool) (A : Bits I → Prop) :
    bulk (sampleLaw G side) A = (seeds G side A).card / (Fintype.card (Word I) : ℝ) := by
  rw [sampleLaw,observed_bulk,flat_bulk]
  simp only [seeds,card_filter,LabelCover.tick,Function.comp_def]

/-- A component is specified by a fixed tree of tests and a query
controller. Its successful cheap region may be chosen arbitrarily. -/
def Affordable (G : I → I → Prop) (s b : ℕ) (A : Bits I → Prop) :=
  ∃ (Y : Type) (a : Scheme Y I) (r D : ℕ) (R : Bits I → Bits Y → Prop)
    (u : QueryTree (Bits Y) Bool Bool D) (l : ℕ),
    Tracks R a ∅ ∧ Narrow r a ∅ ∧
    (∀ z, u.run (answers R z) = true → Allowed G z) ∧
    (∀ x, Legal G x → A x → u.run (answers R x) = true) ∧
    (∀ x, Legal G x → A x → Eluder.cost (Legal G) (Allowed G) R
      (cuts a s) (u.trace (answers R x)) ≤ l) ∧ sharedBits a s r + l ≤ b

theorem Affordable.mass (hg : Balanced G side paint s) (hs : 0 < s)
    (hl : expense*n < Fintype.card I) (ha : Affordable G s m A) :
    bulk (sampleLaw G side) A ≤ (2:ℝ)^m / 2^n := by
  obtain ⟨Y,a,r,D,R,t,l,ht,hn,hu,hv,hc,h⟩ := ha
  have he := (adaptive_mass hg hs ht hn hl hu hv hc).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) h))
  have ho : (0:ℝ) < Fintype.card (Word I) := by exact_mod_cast Fintype.card_pos
  rw [sample_bulk,div_le_div_iff₀ ho (by positivity),mul_comm]
  exact_mod_cast he

theorem random (hg : Balanced G side paint s) (hs : 0 < s)
    (hl : expense*n < Fintype.card I) (ha : ∀ i, Affordable G s m (E i))
    (hj : Joint J) (hi : input J = sampleLaw G side)
    (hf : ∀ i x, J i x = choice J i * input J x) :
    success J E ≤ (2:ℝ)^m / 2^n :=
  hj.independent_rate hf (fun i => by rw [hi]; exact (ha i).mass hg hs hl)

theorem information_bound {b : Ω → ℕ} (hg : Balanced G side paint s) (hs : 0 < s)
    (hl : expense*n < Fintype.card I) (ha : ∀ i, Affordable G s (b i) (E i))
    (hj : Joint J) (hi : input J = sampleLaw G side) :
    ∑ i, bulk (J i) (E i) * (((n:ℝ) - b i) * Real.log 2) ≤
      information J + Real.binEntropy (success J E) := by
  rw [← entropy_eq]
  apply hj.event_bound
  intro i
  simp only [hi,sub_mul,Real.exp_sub,Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2)]
  apply (mul_le_mul_of_nonneg_right ((ha i).mass hg hs hl) (by positivity)).trans_eq
  field_simp

end

end Mettapedia.Combinatorics.WitnessRigidity.WitnessCut
