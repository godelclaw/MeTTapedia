import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderSignMargin

/-!
# Preserving signs on every short balanced set without repeating an edge
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
open Finset CrossRead AnchorGraph
open scoped Classical

noncomputable section

open scoped BigOperators

namespace Dual

variable {X I : Type*} {R T : X → X → Prop} {c p : X → X → ℝ} {a b n m : ℕ}

namespace Fork

namespace Completion

variable {H L : ℕ} {t δ : ℝ} {f : X → ℝ}

namespace Concordance

variable {u : ℤ}

theorem preserve [Fintype X] {S : Finset (X × X)} (h : Ready R c p H L t δ f)
    (hH : 6 ≤ H) (hu : u = 4 ∨ u = -2) (ha : aligned R c H u) (hs : Closed S)
    (hb : 8*added R S ≤ H) (hl : 2*S.card < L) :
    0 < total S (fill R c u) * total S (close R c p u t δ f) := by
  have ht := table h hH hu
  have hs₀ : 0 < S.card := card_pos.mpr hs.alive
  obtain ⟨hl',hu'⟩ := estimate h hs u
  have h₁ : 2 * (S.card:ℝ) < L := by exact_mod_cast hl
  have h₂ : 2 * ((S.card:ℝ)*δ) < 1 := by
    rw [← mul_assoc,← h.length]
    exact mul_lt_mul_of_pos_right h₁ h.step
  exact compare (by linarith [h.high,h.step] : 1 < 2*t)
    (mul_pos (by positivity) h.step) h₂ (whole_total ht.input S) (whole_total ht.output S)
      hl' hu' (fun hj => separated ha hs hj hb)

def tests (c p : X → X → ℝ) (H L : ℕ) :=
  ∀ S : Finset (X × X), Closed S → 8*S.card ≤ H → 2*S.card < L →
    0 < total S c * total S p

def cycles (c p : X → X → ℝ) := ∀ C : Cycle (allEdges X), 0 < C.weight c * C.weight p

theorem tests.cycles [Fintype X] (h : tests c p H L) (hh : 8*Fintype.card X ≤ H)
    (hl : 2*Fintype.card X < L) : cycles c p := by
  intro C
  have hc := card_le_univ C.nodes
  rw [over_edges C c,over_edges C p]
  exact h _ (Closed.cycle C) (by rw [length];omega) (by rw [length];omega)

def Strong (n H L : ℕ) := ∃ (X : Type) (_ : Fintype X) (c p : X → X → ℝ),
  Fintype.card X = n ∧ Table c p H L ∧ Same (allEdges X) c p ∧ tests c p H L ∧ cycles c p

theorem strong (hx : Example n H L) (hH : 6 ≤ H) (hb : 8*n ≤ H) (hl : 2*n < L) :
    Strong n H L := by
  obtain ⟨X,fin,R,c,p,t,δ,f,hn,hr,hc,hs⟩ := hx.prepare (by omega)
  obtain ⟨u,hu,ha⟩ := align hc (by omega)
  have he : tests (fill R c u) (close R c p u t δ f) H L := by
    intro S h hm hL
    have hh : added R S ≤ S.card := card_filter_le _ _
    exact preserve hr hH hu ha h (by omega) hL
  exact ⟨X,fin,_,_,hn,table hr hH hu,signs hr hs hu,he,
    he.cycles (by rw [hn]; exact hb) (by rw [hn]; exact hl)⟩

end Concordance

end Completion

end Fork

end Dual
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
