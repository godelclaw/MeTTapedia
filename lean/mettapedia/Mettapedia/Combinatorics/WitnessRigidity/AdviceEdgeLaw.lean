import Mettapedia.Combinatorics.WitnessRigidity.AdviceForest

/-!
# A sufficient witness space above fifty K points per vertex for K filters
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AdviceChannel
open Finset CrossRead CrossMass SkipLaw SkipTrace SkipProgram PercentRead ProbeProjection ProbeProjection.Rows Isolation LabelCover PrefixFormula PrefixFormula.Scale SkipLoad SkipHosts
open scoped Classical

noncomputable section


theorem slots_increase {v n t u : ℕ} (ht : t ≤ u) : editSlots v n t ≤ editSlots v n u := by
  unfold editSlots budget editedRow editedSize fourSize pieceSize label_size
  gcongr

def editCapacity (v n : ℕ) := editSlots v n (labels v)

theorem edited_large :
    ∃ D : ℕ, 0 < D ∧ ∃ m₀ : ℕ, 0 < m₀ ∧ ∀ m ≥ m₀, ∀ n b : ℕ,
      editCapacity (m+m) n ≤ b →
      ∀ (R K : Type) [Fintype R] [Fintype K], Fintype.card K * (50*(m+m)) < 2 ^ n →
      ∀ (e : Tag (Fin n) ↪ Bits R) (F : K → Finset (Bits (Fin n))),
        RareIssue (dom e b) (sat e b) F (m+m) D := by
  obtain ⟨_,D,_,hD,m₀,hm₀,h₀⟩ := geometric
  refine ⟨D,hD,m₀,hm₀,?_⟩
  intro m hm n b hb R K _ _ hk e F
  have : NeZero m := ⟨by omega⟩
  obtain ⟨G,_,_,h,hr,_,hg⟩ := h₀ m hm
  have hc : Fintype.card (Vertex (Fin m)) = m+m := by simp [Vertex]
  have hl := arc_limit h.degree
  unfold Rich at hr
  rw [hc] at hl hr
  have he : (arcs G).card / 2 ≤ 50 * (m+m) := by omega
  rw [← hc]
  apply graph_law h.sym h.across h.degree (by omega) hg e F
  · rw [hc,Fintype.card_fin]
    exact (slots_increase (Nat.clog_mono_right 2 (he.trans
      (show 50*(m+m) ≤ 100*(m+m) by omega)))).trans hb
  · rw [Fintype.card_fin]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ he) hk

theorem edited_lower :
    ∃ D : ℕ, 0 < D ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ n b : ℕ,
      editCapacity (m+m) n ≤ b →
      ∀ (R K Q : Type) [Fintype R] [Fintype K] [Fintype Q],
        Fintype.card K * (50*(m+m)) < 2 ^ n →
      ∀ (e : Tag (Fin n) ↪ Bits R) (F : K → Finset (Bits (Fin n)))
        (M : Machine (Address b R) Q) (out : Q → K),
        Replication.Solves M out (dom e b) (sat e b) F ((m+m)/95) →
        2^((m+m)/D) < Fintype.card Q := by
  obtain ⟨D,hD,m₀,hm₀,h₀⟩ := edited_large
  refine ⟨D,hD,m₀,?_⟩
  intro m hm n b hb R K Q _ _ _ hk e F M out hs
  exact (h₀ m hm n b hb R K hk e F).lower (by omega) hD hs

end

end Mettapedia.Combinatorics.WitnessRigidity.AdviceChannel
