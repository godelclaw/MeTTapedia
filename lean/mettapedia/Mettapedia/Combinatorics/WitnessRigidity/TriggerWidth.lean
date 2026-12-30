import Mettapedia.Combinatorics.WitnessRigidity.TriggerPadding

/-!
# Lower bounds for every hereditary success test with sufficient covering number
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Trigger
open Finset CrossRead Isolation FiberLift SkipLaw ProbeProjection FiberReserve FiberCorner SkipProgram Replication PrefixFormula PrefixFormula.Scale ProbeProjection.Rows SkipHosts
open scoped Classical

noncomputable section

def Requires (v r b : ℕ) (P : Column (Labels v) r → Prop) :=
  ∀ (A K : Type) [Fintype A] (V Q : A → Type)
    [∀ j, AddCommGroup (V j)] [∀ j, Fintype (Q j)],
    Fintype.card A ≤ 2^b →
    ∀ (e : Names v r) (F : A → K → Column (Labels v) r)
      (M : ∀ j, Machine (Physical v r) (Q j)) (out : ∀ j, Q j → K)
      (w : ∀ j, Physical v r → V j) (s : ∀ j, V j),
      (∀ j, Light (w j) b) →
      Bounded P w s M out (dom e (symbols v r)) (sat e (symbols v r)) F (v/95) →
      ∃ j, 2^b < Fintype.card (Q j)

def Wide (v r s b : ℕ) :=
  ∀ (c : Split v r s) (P : Column (Labels v) (r+s) → Prop),
    Antitone P → (∀ y, ResistantSet P (2^(2*b)) (blocks c y)) →
      Requires v (r+s) b P

theorem wide_at {m D : ℕ} {G : Vertex (Fin m) → Vertex (Fin m) → Prop}
    (hs : ∀ i j, G i j → G j i) (hc : SkipTrace.Across G color)
    (hd : ∀ i, (nb G i).card ≤ 100) (hg : FiberCorner.Resistant D G)
    (hD : 0 < D) (hv : rate D ≤ m+m) :
    ∀ s, Wide (m+m) (repeatCount D) s ((m+m)/rate D) := by
  let v := m+m
  have he : Fintype.card (Vertex (Fin m)) = v := by simp [Vertex,v]
  have hl : Fintype.card (Labels v) = 100*v := Fintype.card_fin _
  have hp := rate_pos D
  have hn : rate D ≤ v := hv
  obtain ⟨T,ht,ht'⟩ := graph_table hs hc hd
    (show 2 ≤ Fintype.card (Labels v) by omega) (by omega)
  intro u c P hP hc' A K _ V Q _ _ hA e F M out w s hw hm
  have hu : Trigger.budget (Fintype.card (Vertex (Fin m)))
      (Fintype.card (Site (Labels v) (repeatCount D+u))) (repeatCount D) ≤
      symbols v (repeatCount D+u) := by
    rw [he,sites]
    exact extended_budget _ _ _
  have ha := padded e c ht ht' hu
  apply robust (L := 100*rate D) (h := v/rate D) hg ht' ha hP hc'
    (by omega) (Nat.div_pos hv hp) _ _ hA _ _ hw
  · rw [he]
    exact hm
  · rw [he]
    exact Nat.div_le_div_left (basic D).2.1 hD
  · rw [hl]
    exact enough hn
  · have hb := ball_bound (D := D) (I := Vertex (Fin m)) (by omega)
    rw [he] at hb ⊢
    exact hb
  · rw [he]
    exact reserve_bound D v

theorem broad :
    ∃ C r : ℕ, 0 < C ∧ 0 < r ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀,
      let v := m+m
      0 < v ∧ ∀ s, Wide v r s (v/C) := by
  obtain ⟨D,hD,m₀,h₀⟩ := FiberCorner.all_large
  refine ⟨rate D,repeatCount D,rate_pos D,copies_pos D,m₀+rate D,?_⟩
  intro m hm
  obtain ⟨G,_,hs,hc,hd,hg⟩ := h₀ m (by omega)
  have := rate_pos D
  exact ⟨by omega,wide_at hs hc hd hg hD (by omega)⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.Trigger
