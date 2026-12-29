import Mettapedia.Combinatorics.WitnessRigidity.AdviceDirected

/-!
# Locally sparse resistant hosts with a single linear scale
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AdviceChannel
open Finset CrossRead CrossMass SkipLaw SkipTrace SkipProgram PercentRead ProbeProjection ProbeProjection.Rows Isolation LabelCover PrefixFormula PrefixFormula.Scale SkipLoad SkipHosts
open scoped Classical

noncomputable section


/-- Retain the graph geometry, its induced matchings and the lower bound
on one and the same host. -/
theorem geometric :
    ∃ B D : ℕ, 0 < B ∧ 0 < D ∧ ∃ m₀ : ℕ, 0 < m₀ ∧ ∀ m ≥ m₀,
      ∃ (G : Vertex (Fin m) → Vertex (Fin m) → Prop)
        (paint : Vertex (Fin m) × Vertex (Fin m) → Dye) (k : ℕ),
        Host G color paint k ∧ Rich G ∧ m+m < B*k ∧ Resistant D G (target G) := by
  obtain ⟨B,hB,m₀,hm₀⟩ := Replication.family
  let D := scale B (Fintype.card Dye)
  refine ⟨B,D,hB,scale_pos _ _,m₀+D^2+1,by omega,?_⟩
  intro m hm
  have : NeZero m := ⟨by omega⟩
  obtain ⟨G,paint,k,h,hg,hk,_⟩ := hm₀ m (by omega)
  refine ⟨G,paint,k,h,hg,hk,resistant (b := B) h hg ?_ ?_⟩
  · simpa only [Vertex,Fintype.card_sum,Fintype.card_fin] using hk
  · rw [show Fintype.card (Vertex (Fin m)) = m+m by simp [Vertex]]
    change D^2 ≤ m+m
    omega

variable {I : Type} [Fintype I] {G : I → I → Prop} {μ : Bits I → ℝ} {D : ℕ}
variable {side : I → Bool}

theorem graph_law {Y R K : Type*} [Fintype Y] [Fintype R] [Fintype K] {b : ℕ}
    (hs : ∀ i j, G i j → G j i) (ha : Across G side)
    (hd : ∀ i, (nb G i).card ≤ 100) (he : 0 < (arcs G).card)
    (hg : Resistant D G μ)
    (e : Tag Y ↪ Bits R) (F : K → Finset (Bits Y))
    (hb : editSlots (Fintype.card I) (Fintype.card Y) (height ((arcs G).card / 2)) ≤ b)
    (hk : Fintype.card K * ((arcs G).card / 2) < 2 ^ Fintype.card Y) :
    RareIssue (dom e b) (sat e b) F (Fintype.card I) D :=
  ((edge_prefix hs ha hd he e hb).mpr hk F).rare hg

end

end Mettapedia.Combinatorics.WitnessRigidity.AdviceChannel
