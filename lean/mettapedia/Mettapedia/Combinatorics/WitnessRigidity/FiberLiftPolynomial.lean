import Mettapedia.Combinatorics.WitnessRigidity.PrefixPolynomial
import Mettapedia.Combinatorics.WitnessRigidity.FiberLiftPool

/-!
# Ordinary formulas with free additive observations and a polynomial pool
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FiberLift
open Finset CrossRead ProbeProjection FiberMonitor FiberReserve FiberCorner ProbeProjection.Rows SkipProgram SkipLaw SkipTrace SkipHosts Isolation PrefixFormula PrefixFormula.Scale
open scoped Classical

noncomputable section

/-- Lists may depend on the encoding, and the program may depend on the list.
The bound counts distinct retested physical bits, including header bits. -/
def PoolLower (D d v n : ℕ) :=
  Nonempty (Header n) ∧ length v n ≤ 6000 * v * labels v ^ 6 ∧
  ∀ (A K : Type) [Fintype A] (V Q : A → Type)
    [∀ j, AddCommGroup (V j)] [∀ j, Fintype (Q j)],
    Fintype.card A ≤ 2^limit v D →
    ∀ (e : Header n) (F : A → K → Finset (Bits (Fin n)))
      (M : ∀ j, Machine (Addresses v n) (Q j)) (out : ∀ j, Q j → K)
      (U : Finset (Finset (Bits (Fin n)))) (w : ∀ j, Addresses v n → V j) (s : ∀ j, V j),
      U.card ≤ length v n ^ d → Pool M out F U → (∀ j, Light (w j) (limit v D)) →
      Selector w s M out (dom e (slots v n)) (sat e (slots v n)) F (v/95) →
      ∃ j, 2^(v/D) < Fintype.card (Q j)

theorem pool_at {m d n D : ℕ} {G : Vertex (Fin m) → Vertex (Fin m) → Prop}
    (hs : ∀ i j, G i j → G j i) (hc : Across G color)
    (hd : ∀ i, (nb G i).card ≤ 100) (hg : FiberCorner.Resistant D G)
    (hv : 1 ≤ m+m) (ht : 13 + 8*d ≤ labels (m+m))
    (hl : (8*d+3) * labels (m+m) ≤ n) (hu : n ≤ labels (m+m)^2) :
    PoolLower D d (m+m) n := by
  let L := Fin (labels (m+m))
  have hn := (regime ht).1.trans hl
  have he : Fintype.card (Vertex (Fin m)) = m+m := by simp [Vertex]
  have ha : Fintype.card (Alphabet L) = 2^labels (m+m) := by
    simp [Alphabet,L]
  have hr : 100*(m+m) ≤ 2^labels (m+m) := Nat.le_pow_clog (by decide) _
  have hq : 2 ≤ Fintype.card (Alphabet L) := by omega
  obtain ⟨T,ht',he'⟩ := graph_table hs hc hd hq (by omega)
  refine ⟨headers hn,length_bound hv hn (by omega) hu,?_⟩
  intro A K _ V Q _ _ hA e F M out U w s hK hU hw' h
  have hk : Fintype.card (Fin n) ≤ 2^height n := by
    rw [Fintype.card_fin];exact Nat.le_pow_clog (by decide) _
  have hb : PrefixFormula.capacity (Fintype.card (Vertex (Fin m)))
      (Fintype.card (Fin n)) (Fintype.card L) (height n) ≤ slots (m+m) n := by
    rw [he,Fintype.card_fin,Fintype.card_fin]
    exact le_rfl
  have hw := encoding e ht' hk hb
  have hsize := polynomial_room hv hn (by omega) hu hl hK
  rw [← he]
  exact pool_lower hg he' hw hq hU (by rw [ha,Fintype.card_fin];exact hsize)
    (by rw [he];exact hA) (by rw [he];exact hw') (by rw [he];exact h)

theorem polynomial :
    ∃ D : ℕ, 0 < D ∧ ∀ d : ℕ, ∃ m₀ : ℕ, ∀ m ≥ m₀,
      ∀ n : ℕ, (8*d+3) * labels (m+m) ≤ n → n ≤ labels (m+m)^2 →
        PoolLower D d (m+m) n := by
  obtain ⟨D,hD,m₀,h₀⟩ := FiberCorner.all_large
  refine ⟨D,hD,fun d => ⟨m₀+2^(13+8*d),?_⟩⟩
  intro m hm n hl hu
  obtain ⟨G,_,hs,hc,hd,hg⟩ := h₀ m ((Nat.le_add_right _ _).trans hm)
  have ht := large_label (show 2^(13+8*d) ≤ m+m by omega)
  have hpos : 0 < (2:ℕ)^(13+8*d) := by positivity
  exact pool_at hs hc hd hg (by omega) ht hl hu

end

end Mettapedia.Combinatorics.WitnessRigidity.FiberLift
