import Mettapedia.Combinatorics.WitnessRigidity.TriplePairs

/-!
# Large and small alphabet results on a common sequence of graphs
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TripleCNF
open Finset CrossRead ProbeProjection SkipLaw SkipHosts SkipLoad SkipProgram RereadGap PrivateFaces
open scoped Classical

noncomputable section

theorem shared_graphs :
    ∃ D : ℕ, 0 < D ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀,
      ∃ G : Vertex (Fin m) → Vertex (Fin m) → Prop,
        GapHard D G ∧ ∃ (f : Vertex (Fin m) × Vertex (Fin m) → Dye) (k : ℕ), Host G color f k := by
  obtain ⟨d,hd,hu⟩ : ∃ d : ℕ, 0 < d ∧ dilation * 10101 ≤ d :=
    ⟨_,Nat.succ_pos _,Nat.le_succ _⟩
  refine ⟨divisor (8*d) (Fintype.card Dye),divisor_pos (by positivity) _,
    d + 4000000 + threshold (8*d) (2+2*Fintype.card Dye),?_⟩
  intro m hm
  obtain ⟨h₁,h₂,h₃⟩ := SkipHosts.sizes hm
  obtain ⟨hl,hr⟩ := parameters hd hu h₁
  obtain ⟨σ,f,h⟩ := exists_host (Fin m) (k := m/d) (by rw [Fintype.card_fin];exact h₂)
    (by rw [Fintype.card_fin];exact hl)
  refine ⟨adj σ,?_,f,m/d,h⟩
  intro Q _ M hs ha
  have : NeZero m := ⟨(lt_of_lt_of_le hd h₁).ne'⟩
  apply RereadGap.lower (b := 8*d) h hs ha (by positivity)
  · simpa only [Vertex,Fintype.card_sum,Fintype.card_fin] using hr
  · simpa only [Vertex,Fintype.card_sum,Fintype.card_fin] using h₃

def SmallAlphabet {I : Type} [Fintype I] (G : I → I → Prop) (E : ℕ) :=
  ∀ (L V : Type) [Fintype L] (e : Labels G L → V), Function.Injective e →
    Fintype.card Dye * Fintype.card L ^ 2 ≤ 99 * E →
    ∃ F : (Bool → L) × Fin ((arcs G).card+1) → Finset V,
      ∀ d, ¬ Decodable G (Fintype.card I/E) e F d

/-- The state lower bound in the larger alphabet and the limitation of
the decoding argument in smaller alphabets hold on the very same graph.
The latter conclusion is about decoding every successful index. -/
theorem paired_large :
    ∃ D : ℕ, 0 < D ∧ ∀ d : ℕ, ∃ m₀ : ℕ, ∀ m ≥ m₀,
      let I := Vertex (Fin m)
      let n := m+m
      let r := pairWidth (gapDenominator D)
      let l := 200*r
      let c := scale r
      ∃ G : I → I → Prop,
        let Y := Full G r l
        let J := Rows I l
        Nonempty (Y ↪ Bits (Names Y)) ∧
        Fintype.card Y ≤ c*n ∧ Fintype.card J ≤ c*n ∧
        size Y J ≤ c*n*3*(Nat.clog 2 c + Nat.clog 2 n + 1) ∧
        GridBound D n d (models (Y := Y) (J := J)) ∧
        SmallAlphabet G (gapDenominator D) ∧
        GridBound D n d (view (raw (V := EdgeBit G r) (I := I) (m := l)) (J := J)) := by
  obtain ⟨D,hD,m₀,h₀⟩ := shared_graphs
  refine ⟨D,hD,fun d => ⟨m₀+64+scale (pairWidth (gapDenominator D))+onset (gapDenominator D*2) (4*d),?_⟩⟩
  intro m hm
  obtain ⟨G,h,f,k,hf⟩ := h₀ m (by omega)
  have he : Fintype.card (Vertex (Fin m)) = m+m := by simp [Vertex]
  have hb := paired_grids (d := d) h hf.sym hf.across hf.degree (by omega)
  have hc := count_bounds (arc_bound hf.degree) (by omega) (pairWidth (gapDenominator D))
  dsimp only at hb
  rw [he] at hb hc
  refine ⟨G,names _,hc.1,hc.2,hb.1,hb.2.1,?_,hb.2.2⟩
  intro L V _ e he' hq
  exact host_obstruction hf (by omega) he' hq

end

end Mettapedia.Combinatorics.WitnessRigidity.TripleCNF
