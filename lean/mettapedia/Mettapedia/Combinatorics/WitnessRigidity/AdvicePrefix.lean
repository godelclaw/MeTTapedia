import Mettapedia.Combinatorics.WitnessRigidity.AdviceMenus

/-!
# Visible input laws for polynomial menus of isolating filters
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AdviceChannel
open Finset CrossRead CrossMass SkipLaw SkipTrace SkipProgram PercentRead ProbeProjection.Rows SkipHosts Isolation PrefixFormula PrefixFormula.Scale
open scoped Classical

noncomputable section

def InputLaws {J : Type} [Fintype J] (D d v n : ℕ) (R : Bits J → Prop)
    (H : Bits J → Bits (Fin n) → Prop) :=
    (∃ ν, UniqueLaw ν R H ∧
      ∀ (K : Type) [Fintype K] (F : K → Finset (Bits (Fin n))),
        AnswerBound ν id (Allowed R H F) (2^(v/D)) (v/95)
          (mixed v D (Fintype.card K) (2^labels v) n)) ∧
    ∀ (K : Type) [Fintype K] (F : K → Finset (Bits (Fin n))), Fintype.card K ≤ length v n ^ d →
      ∃ ν, UniqueLaw ν R H ∧ AnswerBound ν id (Allowed R H F) (2^(v/D)) (v/95) (tail v D)

/-- The first law handles all lists simultaneously. A law chosen after
fixing the list has no exceptional-template term. -/
def PrefixLaws (D d v n : ℕ) :=
  Nonempty (Header n) ∧ length v n ≤ 6000 * v * labels v ^ 6 ∧
  ∀ e : Header n,
    let R := dom e (slots v n)
    let H := sat e (slots v n)
    InputLaws D d v n R H

theorem prefix_at {m d n D : ℕ} {G : Vertex (Fin m) → Vertex (Fin m) → Prop}
    (hs : ∀ i j, G i j → G j i) (hc : Across G color)
    (hd : ∀ i, (nb G i).card ≤ 100) (hg : Resistant D G (target G))
    (hv : 1 ≤ m+m) (ht : 13 + 8*d ≤ labels (m+m))
    (hl : (8*d+3) * labels (m+m) ≤ n) (hu : n ≤ labels (m+m)^2) :
    PrefixLaws D d (m+m) n := by
  let L := Fin (labels (m+m))
  have hn := (regime ht).1.trans hl
  have he : Fintype.card (Vertex (Fin m)) = m+m := by simp [Vertex]
  have ha : Fintype.card (Alphabet L) = 2^labels (m+m) := by
    simp [Alphabet,L]
  have hr : 100*(m+m) ≤ 2^labels (m+m) := Nat.le_pow_clog (by decide) _
  have hq : 2 ≤ Fintype.card (Alphabet L) := by omega
  obtain ⟨T,ht',he'⟩ := graph_table hs hc hd hq (by omega)
  refine ⟨headers hn,length_bound hv hn (by omega) hu,?_⟩
  intro e
  have hk : Fintype.card (Fin n) ≤ 2^height n := by
    rw [Fintype.card_fin];exact Nat.le_pow_clog (by decide) _
  have hb : PrefixFormula.capacity (Fintype.card (Vertex (Fin m)))
      (Fintype.card (Fin n)) (Fintype.card L) (height n) ≤ slots (m+m) n := by
    rw [he,Fintype.card_fin,Fintype.card_fin]
    exact le_rfl
  have hw := encoding e ht' hk hb
  dsimp only [InputLaws]
  constructor
  · have hh := universal hg he' hw hq
    simp only [he,ha,Fintype.card_fin n] at hh
    exact hh
  intro K _ F hK
  have hsize := polynomial_room hv hn (by omega) hu hl hK
  have hh := fixed hg he' hw hq F (by rw [ha,Fintype.card_fin];exact hsize)
  rw [he] at hh
  exact hh

theorem polynomial :
    ∃ D : ℕ, 0 < D ∧ ∀ d : ℕ, ∃ m₀ : ℕ, ∀ m ≥ m₀,
      ∀ n : ℕ, (8*d+3) * labels (m+m) ≤ n → n ≤ labels (m+m)^2 →
        PrefixLaws D d (m+m) n := by
  obtain ⟨D,hD,m₀,h₀⟩ := AdviceChannel.all_large
  refine ⟨D,hD,fun d => ⟨m₀+2^(13+8*d),?_⟩⟩
  intro m hm n hl hu
  obtain ⟨G,_,hs,hc,hd,hg⟩ := h₀ m ((Nat.le_add_right _ _).trans hm)
  have ht := large_label (show 2^(13+8*d) ≤ m+m by omega)
  have hpos : 0 < (2:ℕ)^(13+8*d) := by positivity
  exact AdviceChannel.prefix_at hs hc hd hg (by omega) ht hl hu

end

end Mettapedia.Combinatorics.WitnessRigidity.AdviceChannel
