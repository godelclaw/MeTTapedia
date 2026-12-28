import Mettapedia.Combinatorics.WitnessRigidity.GapLock

/-!
# Full observation of an injective code of edge labels
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.RereadGap
open Finset CrossRead CrossMass SkipLaw SkipProgram ProbeProjection
open scoped Classical

noncomputable section

variable {I : Type} [Fintype I] {G : I → I → Prop} {x : Bits I}
variable {L V K : Type*} {D g : ℕ}
variable {J : Type*} {Q : Type} [Fintype Q] [Fintype J] [Fintype K]
variable {p : Wiring I J} {M : Machine J Q} {out : Q → K}
variable {ok : Bits I → K → Prop} {yes : K → Prop}

omit [Fintype J] [Fintype K] in
theorem hard_between (h : GapHard D G)
    (hs : Between (p.pull (relabel M (yes ∘ out))) (Legal G)
      (near G (Fintype.card I / gapDenominator D)) (Fintype.card I / 10000)) :
    2^(Fintype.card I / D) ≤ Fintype.card Q :=
  h Q _ hs.1 hs.2

omit [Fintype K] in
theorem hard_select (h : GapHard D G)
    (hd : Separates ok yes (Legal G) (near G (Fintype.card I / gapDenominator D)))
    (hs : ∀ x, Selects M out (p.bit x) (ok x) (Fintype.card I / 10000))
    (hp : p.Separate univ) :
    2^(Fintype.card I / D) ≤ Fintype.card Q :=
  hard_between h (selector hd (fun x _ => hs x)
    (by rw [(p.duplicates_zero univ).mpr hp,Nat.add_zero]))

def width (D : ℕ) := 2*gapDenominator D

abbrev Alphabet (D : ℕ) := Bits (Fin (width D))

theorem enough (D n K : ℕ) (hk : K ≤ 2^n) :
    2^n * K < Fintype.card (Alphabet D) ^ (n / gapDenominator D + 1) := by
  have he : 0 < gapDenominator D := by unfold gapDenominator; omega
  have hh : n < (n / gapDenominator D + 1) * gapDenominator D :=
    (Nat.div_lt_iff_lt_mul he).mp (Nat.lt_succ_self _)
  refine lt_of_le_of_lt (Nat.mul_le_mul_left _ hk) ?_
  have ha (l : ℕ) : Fintype.card (Bits (Fin l)) = 2^l := by simp [Bits]
  rw [ha (width D),← pow_add,← pow_mul,width]
  apply Nat.pow_lt_pow_right (by decide)
  rw [Nat.mul_assoc,Nat.mul_comm (gapDenominator D)]
  omega

/-- The witness code, all its auxiliary features, and the filters are fixed
before the designated labeling is chosen. The machine may be specialized
even to that labeling. -/
theorem code_lower (h : GapHard D G)
    (e : Labels G (Alphabet D) → V) (he : Function.Injective e)
    (F : K → Finset V) (hk : Fintype.card K ≤ 2^Fintype.card I) :
    ∃ d : Labels G (Alphabet D),
      (∀ x, fiber (restriction G (Alphabet D)) e d x (e d)) ∧
      ∀ (J : Type) [Fintype J] (p : Wiring I J), p.Separate univ →
      ∀ (Q : Type) [Fintype Q] (M : Machine J Q) (out : Q → K),
      (∀ x, Selects M out (p.bit x)
        (Isolation.Success (fiber (restriction G (Alphabet D)) e d x) F)
        (Fintype.card I / 10000)) →
      2^(Fintype.card I / D) ≤ Fintype.card Q := by
  obtain ⟨d,hd⟩ := lock_decode G _ e he F (enough D _ _ hk)
  exact ⟨d,center _ e d,fun _ _ _ hp _ _ _ _ hs => hard_select h hd hs hp⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.RereadGap
