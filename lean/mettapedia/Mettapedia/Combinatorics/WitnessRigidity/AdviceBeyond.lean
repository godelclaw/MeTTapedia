import Mettapedia.Combinatorics.WitnessRigidity.PrefixGroups
import Mettapedia.Combinatorics.WitnessRigidity.AdviceSelective

/-!
# Exponential selector bounds past the unrestricted-list threshold
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AdviceChannel
open Finset CrossRead CrossMass SkipLaw SkipTrace SkipProgram PercentRead ProbeProjection ProbeProjection.Rows Isolation LabelCover PrefixFormula PrefixFormula.Scale
open scoped Classical

noncomputable section

variable {I : Type} {Y R K L : Type*} [Fintype I] [Fintype Y] [Fintype R]
variable {s : Finset (Bits I)} {T : I → Finset L} {b k t : ℕ}

variable [Fintype K] {F : K → Finset (Bits Y)} {e : Tag Y ↪ Bits R}
variable {u r a n q : ℕ}

variable {h : ℕ}

theorem groups_enough {e : Tag (Fin n) ↪ Bits R}
    (hp : Proper s) (hs : 16 ≤ (basis s).card)
    (ht : ∀ i, (rows s i).card ≤ 100)
    (hb : editSlots (Fintype.card I) n (height (basis s).card) ≤ b)
    (hm : Room k (basis s).card n u r) (ha : groupsSize n h t ≤ b)
    (hu : 4*u ≤ t*h) : EveryValid s e b k := by
  intro K _ hk F hf
  have hh := hm.mono hk le_rfl
  rw [← Fintype.card_fin n] at hh hb ha
  exact selective_formula hp hs ht hb hh (groups_valid hf ha) hu

variable {G : I → I → Prop} {side : I → Bool} {μ : Bits I → ℝ} {D : ℕ}

theorem graph_small (hs : ∀ i j, G i j → G j i) (ha : Across G side)
    (hd : ∀ i, (nb G i).card ≤ 100) (he : 32 ≤ (arcs G).card)
    (hg : Resistant D G μ)
    (hb : editSlots (Fintype.card I) (Fintype.card Y) (height ((arcs G).card / 2)) ≤ b)
    (hm : Room (Fintype.card K) ((arcs G).card / 2) (Fintype.card Y) u r)
    (hi : IsolatesSmall F a) (hu : 4*u ≤ a) :
    RareIssue (dom e b) (sat e b) F (Fintype.card I) D := by
  have hc := edge_card hs ha
  have hl : (arcs G).card / 2 = (basis (forbidden G)).card := by omega
  rw [hl] at hb hm
  exact DirectedFormula.rare (selective_formula (forbidden_proper G) (by omega)
    (fun i => (edge_rows hs ha i).trans (hd i)) hb hm hi hu) hg

theorem beyond :
    ∃ D : ℕ, 0 < D ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ n b h t u r : ℕ,
      editCapacity (m+m) n ≤ b → groupsSize n h t ≤ b → 4*u ≤ t*h →
      ∀ (R K Q : Type) [Fintype R] [Fintype K] [Fintype Q],
        Room (Fintype.card K) (50*(m+m)) n u r →
      ∀ (e : Tag (Fin n) ↪ Bits R) (F : K → Finset (Bits (Fin n)))
        (M : Machine (Address b R) Q) (out : Q → K),
        Replication.Solves M out (dom e b) (sat e b) F ((m+m)/95) →
        2^((m+m)/D) < Fintype.card Q := by
  obtain ⟨_,D,_,hD,m₀,hm₀,h₀⟩ := geometric
  refine ⟨D,hD,m₀,?_⟩
  intro m hm n b h₁ t u r hb ha hu R K Q _ _ _ hk e F M out hh
  have : NeZero m := ⟨by omega⟩
  obtain ⟨G,_,_,h,hr,_,hg⟩ := h₀ m hm
  have hc : Fintype.card (SkipHosts.Vertex (Fin m)) = m+m := by simp [SkipHosts.Vertex]
  have hl := arc_limit h.degree
  unfold Rich at hr
  rw [hc] at hl hr
  have he : (arcs G).card / 2 ≤ 50 * (m+m) := by omega
  rw [← hc] at hh ⊢
  have hi := groups_selector hh (by rw [Fintype.card_fin];exact ha :
    groupsSize (Fintype.card (Fin n)) h₁ t ≤ b)
  refine (graph_small h.sym h.across h.degree (by omega) hg ?_ (u := u) (r := r)
    ?_ hi hu).lower (by rw [hc];omega) hD hh
  · rw [hc,Fintype.card_fin]
    exact (slots_increase (Nat.clog_mono_right 2 (he.trans
      (show 50*(m+m) ≤ 100*(m+m) by omega)))).trans hb
  · rw [Fintype.card_fin]
    exact hk.mono le_rfl he

end

end Mettapedia.Combinatorics.WitnessRigidity.AdviceChannel
