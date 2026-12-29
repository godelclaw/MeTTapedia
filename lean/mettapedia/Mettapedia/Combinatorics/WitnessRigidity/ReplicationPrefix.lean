import Mettapedia.Combinatorics.WitnessRigidity.PrefixPolynomial
import Mettapedia.Combinatorics.WitnessRigidity.ReplicationSelection

/-!
# Formula selectors under an input-dependent replication bound
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Replication
open Finset CrossRead CrossMass SkipTrace SkipProgram ProbeProjection.Rows SkipLaw SkipHosts Isolation PrefixFormula PrefixFormula.Scale
open scoped Classical

noncomputable section

/-- Lists may depend on the encoding, and the program may depend on the list.
The bound counts distinct retested physical bits, including header bits. -/
def PrefixLower (D d v n : ℕ) :=
  Nonempty (Header n) ∧ length v n ≤ 6000 * v * labels v ^ 6 ∧
  ∀ (K Q : Type) [Fintype K] [Fintype Q], Fintype.card K ≤ length v n ^ d →
    ∀ (e : Header n) (F : K → Finset (Bits (Fin n)))
      (M : Machine (Addresses v n) Q) (out : Q → K),
      Replication.Solves M out (dom e (slots v n)) (sat e (slots v n)) F (v/95) →
      2^(v/D) < Fintype.card Q

theorem prefix_at {m d n D : ℕ} {G : Vertex (Fin m) → Vertex (Fin m) → Prop}
    (hs : ∀ i j, G i j → G j i) (hc : Across G color)
    (hd : ∀ i, (nb G i).card ≤ 100) (hg : Replication.Hard D G)
    (hv : 1 ≤ m+m) (ht : 13 + 8*d ≤ labels (m+m))
    (hl : (8*d+3) * labels (m+m) ≤ n) (hu : n ≤ labels (m+m)^2) :
    PrefixLower D d (m+m) n := by
  let L := Fin (labels (m+m))
  have hn := (regime ht).1.trans hl
  have he : Fintype.card (Vertex (Fin m)) = m+m := by simp [Vertex]
  have ha : Fintype.card (Alphabet L) = 2^labels (m+m) := by
    simp [Alphabet,L]
  have hr : 100*(m+m) ≤ 2^labels (m+m) := Nat.le_pow_clog (by decide) _
  have hq : 2 ≤ Fintype.card (Alphabet L) := by omega
  obtain ⟨T,ht',he'⟩ := graph_table hs hc hd hq (by omega)
  refine ⟨headers hn,length_bound hv hn (by omega) hu,?_⟩
  intro K Q _ _ hK e F M out h
  have hk : Fintype.card (Fin n) ≤ 2^height n := by
    rw [Fintype.card_fin];exact Nat.le_pow_clog (by decide) _
  have hb : PrefixFormula.capacity (Fintype.card (Vertex (Fin m)))
      (Fintype.card (Fin n)) (Fintype.card L) (height n) ≤ slots (m+m) n := by
    rw [he,Fintype.card_fin,Fintype.card_fin]
    exact le_rfl
  have hw := encoding e ht' hk hb
  have hsize := polynomial_room hv hn (by omega) hu hl hK
  rw [← he]
  exact Replication.selection_lower hg he' hw hq F (by rw [ha,Fintype.card_fin];exact hsize)
    (by rw [he];exact h)

theorem polynomial :
    ∃ D : ℕ, 0 < D ∧ ∀ d : ℕ, ∃ m₀ : ℕ, ∀ m ≥ m₀,
      ∀ n : ℕ, (8*d+3) * labels (m+m) ≤ n → n ≤ labels (m+m)^2 →
        PrefixLower D d (m+m) n := by
  obtain ⟨D,hD,m₀,h₀⟩ := Replication.all_large
  refine ⟨D,hD,fun d => ⟨m₀+2^(13+8*d),?_⟩⟩
  intro m hm n hl hu
  obtain ⟨G,_,hs,hc,hd,hg⟩ := h₀ m ((Nat.le_add_right _ _).trans hm)
  have ht := large_label (show 2^(13+8*d) ≤ m+m by omega)
  have hpos : 0 < (2:ℕ)^(13+8*d) := by positivity
  exact prefix_at hs hc hd hg (by omega) ht hl hu

end

end Mettapedia.Combinatorics.WitnessRigidity.Replication
