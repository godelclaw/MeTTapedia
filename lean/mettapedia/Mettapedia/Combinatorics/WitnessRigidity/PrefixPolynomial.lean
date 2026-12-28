import Mettapedia.Combinatorics.WitnessRigidity.PrefixScale

/-!
# Exponential state lower bounds for every polynomial list size
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PrefixFormula.Scale
open Finset CrossRead ProbeProjection.Rows Isolation SkipProgram
open scoped Classical

noncomputable section

abbrev Header (n : ℕ) := Tag (Fin n) ↪ Bits (Fin (height n+1))

/-- The state bound applies simultaneously to every header code and every
list of the indicated size. Only satisfiable formulas impose obligations. -/
def Lower (D d v n : ℕ) :=
  Nonempty (Header n) ∧ length v n ≤ 6000 * v * labels v ^ 6 ∧
  ∀ (K Q : Type) [Fintype K] [Fintype Q], Fintype.card K ≤ length v n ^ d →
    ∀ (e : Header n) (F : K → Finset (Bits (Fin n)))
      (M : Machine (Addresses v n) Q) (out : Q → K),
      Solves M out (dom e (slots v n)) (sat e (slots v n)) F (v/10000) →
      2^(v/D) ≤ Fintype.card Q

theorem regime {v d : ℕ} (ht : 13 + 8*d ≤ labels v) :
    4 ≤ (8*d+3) * labels v ∧ (8*d+3) * labels v ≤ labels v ^ 2 := by
  constructor
  · have := Nat.le_mul_of_pos_left (labels v) (show 0 < 8*d+3 by omega)
    omega
  · rw [sq]
    exact Nat.mul_le_mul_right _ (by omega)

/-- For an arbitrary fixed exponent, every witness arity between the
linear and quadratic functions of the logarithm works. -/
theorem polynomial :
    ∃ D : ℕ, 0 < D ∧ ∀ d : ℕ, ∃ m₀ : ℕ, ∀ m ≥ m₀,
      ∀ n : ℕ, (8*d+3) * labels (m+m) ≤ n → n ≤ labels (m+m)^2 →
        Lower D d (m+m) n := by
  obtain ⟨D,hD,m₀,h₀⟩ := PrefixFormula.all_large
  refine ⟨D,hD,fun d => ⟨m₀+2^(13+8*d),?_⟩⟩
  intro m hm n hl hu
  have ht := large_label (show 2^(13+8*d) ≤ m+m by omega)
  have hn := (regime ht).1.trans hl
  have hpos : 0 < (2:ℕ)^(13+8*d) := by positivity
  have hv : 1 ≤ m+m := by omega
  have hr : 100*(m+m) ≤ 2^labels (m+m) := Nat.le_pow_clog (by decide) _
  refine ⟨headers hn,length_bound hv hn (by omega) hu,?_⟩
  intro K Q _ _ hK e F M out h
  exact h₀ m (by omega) n (labels (m+m)) (height n) (slots (m+m) n)
    (Nat.le_pow_clog (by decide) _) le_rfl (by omega) hr _ K Q
    (polynomial_room hv hn (by omega) hu hl hK) e F M out h

theorem two_scales :
    ∃ D : ℕ, 0 < D ∧ ∀ d : ℕ, ∃ m₀ : ℕ, ∀ m ≥ m₀,
      Lower D d (m+m) ((8*d+3) * labels (m+m)) ∧
      Lower D d (m+m) (labels (m+m)^2) := by
  obtain ⟨D,hD,h⟩ := polynomial
  refine ⟨D,hD,?_⟩
  intro d
  obtain ⟨m₀,h₀⟩ := h d
  refine ⟨m₀+2^(13+8*d),?_⟩
  intro m hm
  have ht := large_label (show 2^(13+8*d) ≤ m+m by omega)
  have hh := h₀ m ((Nat.le_add_right _ _).trans hm)
  exact ⟨hh _ le_rfl (regime ht).2,hh _ (regime ht).2 le_rfl⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.PrefixFormula.Scale
