import Mettapedia.Combinatorics.WitnessRigidity.AdvicePair

/-!
# At equality the state bound holds for every selector on every valid list
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AdviceChannel
open Finset CrossRead CrossMass SkipLaw SkipTrace SkipProgram PercentRead ProbeProjection ProbeProjection.Rows Isolation LabelCover PrefixFormula PrefixFormula.Scale
open scoped Classical

noncomputable section

variable {I : Type} {Y R K L : Type*} [Fintype I] [Fintype Y] [Fintype R]
variable {s : Finset (Bits I)} {T : I → Finset L} {b k t : ℕ}

variable [Fintype K] {F : K → Finset (Bits Y)} {e : Tag Y ↪ Bits R}
variable {G : I → I → Prop} {side : I → Bool} {μ : Bits I → ℝ} {D : ℕ}

theorem graph_pair (hs : ∀ i j, G i j → G j i) (ha : Across G side)
    (hd : ∀ i, (nb G i).card ≤ 100) (he : 4 ≤ (arcs G).card)
    (hg : Resistant D G μ)
    (hb : editSlots (Fintype.card I) (Fintype.card Y) (height ((arcs G).card / 2)) ≤ b)
    (hk : Fintype.card K * ((arcs G).card / 2) ≤ 2 ^ Fintype.card Y)
    (hi : IsolatesSmall F 2) : RareIssue (dom e b) (sat e b) F (Fintype.card I) D := by
  have hc := edge_card hs ha
  have hu : (arcs G).card / 2 = (basis (forbidden G)).card := by omega
  rw [hu] at hb hk
  apply DirectedFormula.rare _ hg
  exact pair_formula (forbidden_proper G) (by omega)
    (fun i => (edge_rows hs ha i).trans (hd i)) hb hk hi

theorem graph_selector (hs : ∀ i j, G i j → G j i) (ha : Across G side)
    (hd : ∀ i, (nb G i).card ≤ 100) (he : 4 ≤ (arcs G).card)
    (hg : Resistant D G μ) (hD : 0 < D)
    (hb : editSlots (Fintype.card I) (Fintype.card Y) (height ((arcs G).card / 2)) ≤ b)
    (hk : Fintype.card K * ((arcs G).card / 2) ≤ 2 ^ Fintype.card Y)
    {Q : Type} [Fintype Q] {M : Machine (Address b R) Q} {out : Q → K}
    (h : Replication.Solves M out (dom e b) (sat e b) F (Fintype.card I / 95)) :
    2 ^ (Fintype.card I / D) < Fintype.card Q := by
  have hv : 0 < Fintype.card I := by have := arc_limit hd;omega
  have hi := finite_selector h ((pair_slots hv).trans hb)
  exact (graph_pair hs ha hd he hg hb hk hi).lower hv hD h

theorem valid_lower :
    ∃ D : ℕ, 0 < D ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ n b : ℕ,
      editCapacity (m+m) n ≤ b →
      ∀ (R K Q : Type) [Fintype R] [Fintype K] [Fintype Q],
        Fintype.card K * (50*(m+m)) ≤ 2 ^ n →
      ∀ (e : Tag (Fin n) ↪ Bits R) (F : K → Finset (Bits (Fin n)))
        (M : Machine (Address b R) Q) (out : Q → K),
        Replication.Solves M out (dom e b) (sat e b) F ((m+m)/95) →
        2^((m+m)/D) < Fintype.card Q := by
  obtain ⟨_,D,_,hD,m₀,hm₀,h₀⟩ := geometric
  refine ⟨D,hD,m₀,?_⟩
  intro m hm n b hb R K Q _ _ _ hk e F M out hh
  have : NeZero m := ⟨by omega⟩
  obtain ⟨G,_,_,h,hr,_,hg⟩ := h₀ m hm
  have hc : Fintype.card (SkipHosts.Vertex (Fin m)) = m+m := by simp [SkipHosts.Vertex]
  have hl := arc_limit h.degree
  unfold Rich at hr
  rw [hc] at hl hr
  have he : (arcs G).card / 2 ≤ 50 * (m+m) := by omega
  rw [← hc] at hh ⊢
  refine graph_selector h.sym h.across h.degree (by omega) hg hD ?_ ?_ hh
  · rw [hc,Fintype.card_fin]
    exact (slots_increase (Nat.clog_mono_right 2 (he.trans
      (show 50*(m+m) ≤ 100*(m+m) by omega)))).trans hb
  · rw [Fintype.card_fin]
    exact (Nat.mul_le_mul_left _ he).trans hk

end

end Mettapedia.Combinatorics.WitnessRigidity.AdviceChannel
