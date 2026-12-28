import Mettapedia.Combinatorics.WitnessRigidity.TripleShort

/-!
# Quasilinear bit length for both observation conventions
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TripleCNF
open Finset CrossRead ProbeProjection SkipHosts RereadGap
open scoped Classical

noncomputable section


/-- For every sufficiently large even n and every fixed polynomial degree.
The same graph, dimensions and coordinate meanings work for both views.
A valid list for the entire grid domain exists of size at most B squared,
where B is the bit length. The lower bound applies to each fixed list
with at most B to the power d columns, including non-affine columns. -/
theorem all_large :
    ∃ D : ℕ, 0 < D ∧ ∀ d : ℕ, ∃ m₀ : ℕ, ∀ m ≥ m₀,
      let I := Vertex (Fin m)
      let n := m+m
      let r := shortWidth D
      let l := 200*r
      let c := scale r
      ∃ G : I → I → Prop,
        let Y := Full G r l
        let J := Rows I l
        Nonempty (Y ↪ Bits (Names Y)) ∧
        Fintype.card Y ≤ c*n ∧ Fintype.card J ≤ c*n ∧
        size Y J ≤ c*n*3*(Nat.clog 2 c + Nat.clog 2 n + 1) ∧
        GridBound D n d (models (Y := Y) (J := J)) ∧
        GridBound D n d (view (raw (V := EdgeBit G r) (I := I) (m := l)) (J := J)) := by
  obtain ⟨D,hD,m₀,h₀⟩ := RereadGap.all_large
  refine ⟨D,hD,fun d => ⟨m₀+64+scale (shortWidth D)+onset (gapDenominator D) (4*d),?_⟩⟩
  intro m hm
  obtain ⟨G,hs,_,hd,h⟩ := h₀ m (by omega)
  have he : Fintype.card (Vertex (Fin m)) = m+m := by simp [Vertex]
  have hb := short_grids (d := d) h hs hd (by omega)
  have hc := count_bounds (arc_bound hd) (by omega) (shortWidth D)
  dsimp only at hb
  rw [he] at hb hc
  exact ⟨G,names _,hc.1,hc.2,hb⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.TripleCNF
