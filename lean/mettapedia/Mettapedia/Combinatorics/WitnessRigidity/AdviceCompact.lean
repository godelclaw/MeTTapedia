import Mettapedia.Combinatorics.WitnessRigidity.AdviceArity

/-!
# Formula selection with a smaller witness dimension
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AdviceChannel
open Finset CrossRead CrossMass SkipLaw SkipTrace SkipProgram PercentRead ProbeProjection.Rows SkipHosts Isolation LabelCover PrefixFormula PrefixFormula.Scale
open scoped Classical

noncomputable section

abbrev CellAddress (v n : ℕ) := Address (allocation v n) (Fin (height n+1))

theorem physical_exact (v n : ℕ) :
    Fintype.card (CellAddress v n) = physical v n := by
  simp [CellAddress,Address,physical,Fintype.card_option]

def Compact (D d v n : ℕ) :=
  Nonempty (Header n) ∧ physical v n ≤ 24000*v*labels v^7 ∧
  ∀ (K Q : Type) [Fintype K] [Fintype Q], Fintype.card K ≤ physical v n ^ d →
    ∀ (e : Header n) (F : K → Finset (Bits (Fin n)))
      (M : Machine (CellAddress v n) Q) (out : Q → K),
      Replication.Solves M out (dom e (allocation v n)) (sat e (allocation v n)) F (v/95) →
      2^(v/D) < Fintype.card Q

theorem compact_large :
    ∃ D : ℕ, 0 < D ∧ ∀ d : ℕ, ∃ m₀ : ℕ, ∀ m ≥ m₀,
      arity (labels (m+m)) d ≤ labels (m+m)^2 ∧
      ∀ n : ℕ, arity (labels (m+m)) d ≤ n → n ≤ labels (m+m)^2 →
        Compact D d (m+m) n := by
  obtain ⟨D,hD,m₀,h₀⟩ := lookup_deterministic
  refine ⟨D,hD,fun d => ⟨m₀+2^(16*d+7),?_⟩⟩
  intro m hm
  have ht := large_label (show 2^(16*d+7) ≤ m+m by omega)
  refine ⟨arity_le ht,?_⟩
  intro n hl hu
  have hn : 4 ≤ n := by unfold arity at hl; omega
  have hb : 0 < (2:ℕ)^(16*d+7) := by positivity
  have hv : 1 ≤ m+m := by omega
  refine ⟨headers hn,physical_bound hv hn (by omega) hu,?_⟩
  intro K Q _ _ hk e F M out h
  exact h₀ m (by omega) n (labels (m+m)) (height n) (allocation (m+m) n)
    (Nat.le_pow_clog (by decide) _) le_rfl (by omega) (Nat.le_pow_clog (by decide) _)
    _ K Q (lookup_room hv hn (by omega) hu hl hk) e F M out h

end

end Mettapedia.Combinatorics.WitnessRigidity.AdviceChannel
