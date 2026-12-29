import Mettapedia.Combinatorics.WitnessRigidity.AdviceDeterministic
import Mettapedia.Combinatorics.WitnessRigidity.AdviceLookup

/-!
# Trading formula length against the number of admissible filters
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AdviceChannel
open Finset CrossRead CrossMass SkipLaw SkipTrace SkipProgram PercentRead ProbeProjection.Rows SkipHosts Isolation LabelCover PrefixFormula
open scoped Classical

noncomputable section

variable {I Y R : Type} [Fintype I] [Fintype Y] [Fintype R]
variable {G : I → I → Prop} {μ : Bits I → ℝ} {D b k t : ℕ}

theorem lookup_laws {side : I → Bool}
    (hs : ∀ i j, G i j → G j i) (ha : Across G side)
    (hd : ∀ i, (nb G i).card ≤ 100) (hg : Resistant D G μ)
    (e : Tag Y ↪ Bits R) (hk : Fintype.card Y ≤ 2^k)
    (hb : lookupCapacity (Fintype.card I) (Fintype.card Y) t k ≤ b)
    (ht : 0 < t) (hl : 100 * Fintype.card I ≤ 2^t) :
    Laws (dom e b) (sat e b) (Fintype.card I) D (24*t*2^t) := by
  have hq : 2 ≤ Fintype.card (Letter t) := by
    rw [letters]
    exact Nat.one_lt_pow ht.ne' (by decide)
  obtain ⟨T,hr,he⟩ := graph_table hs ha hd hq (by rw [letters];exact hl)
  exact (lookup_realizes e hr hk hb).laws (lookup_deletions ht) hg he

/-- A fixed list of length K now needs room proportional to K times
q log q, with q equal to the number of labels. -/
theorem lookup_large :
    ∃ D : ℕ, 0 < D ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ n t k b : ℕ,
      n ≤ 2^k → lookupCapacity (m+m) n t k ≤ b → 0 < t → 100*(m+m) ≤ 2^t →
      ∀ (R : Type) [Fintype R] (e : Tag (Fin n) ↪ Bits R),
        Laws (dom e b) (sat e b) (m+m) D (24*t*2^t) := by
  obtain ⟨D,hD,m₀,h₀⟩ := AdviceChannel.all_large
  refine ⟨D,hD,m₀,?_⟩
  intro m hm n t k b hk hb ht hl R _ e
  obtain ⟨G,_,hs,ha,hd,hg⟩ := h₀ m hm
  have he : Fintype.card (Vertex (Fin m)) = m+m := by simp [Vertex]
  rw [← he] at hl hb ⊢
  exact lookup_laws hs ha hd hg e (by rw [Fintype.card_fin];exact hk)
    (by rw [Fintype.card_fin];exact hb) ht hl

theorem lookup_deterministic :
    ∃ D : ℕ, 0 < D ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ n t k b : ℕ,
      n ≤ 2^k → lookupCapacity (m+m) n t k ≤ b → 0 < t → 100*(m+m) ≤ 2^t →
      ∀ (R K Q : Type) [Fintype R] [Fintype K] [Fintype Q],
        Fintype.card K * (24*t*2^t) < 2^n →
      ∀ (e : Tag (Fin n) ↪ Bits R) (F : K → Finset (Bits (Fin n)))
        (M : Machine (Address b R) Q) (out : Q → K),
        Replication.Solves M out (dom e b) (sat e b) F ((m+m)/95) →
        2^((m+m)/D) < Fintype.card Q := by
  obtain ⟨D,hD,m₀,h₀⟩ := lookup_large
  refine ⟨D,hD,m₀+1,?_⟩
  intro m hm n t k b hk hb ht hl R K Q _ _ _ hF e F M out h
  exact (h₀ m (by omega) n t k b hk hb ht hl R e).lower (by omega) hD
    (by rw [Fintype.card_fin]; exact hF) h

end

end Mettapedia.Combinatorics.WitnessRigidity.AdviceChannel
