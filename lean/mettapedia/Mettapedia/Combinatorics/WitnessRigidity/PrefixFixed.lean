import Mettapedia.Combinatorics.WitnessRigidity.PrefixSubdimension

/-!
# Preselected hard formula families with a common layout
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PrefixFormula.Scale
open Finset CrossRead ProbeProjection ProbeProjection.Rows LabelCover Isolation SkipProgram SkipLaw SkipHosts SkipTrace
open scoped Classical

noncomputable section


abbrev Double (v n : ℕ) := Address (2*slots v n) (Fin (height n+1))

theorem double_bits (v n : ℕ) : Fintype.card (Double v n) = 2 * length v n := by
  simp [Double,Address,length,mul_assoc]

def Fixed (D m d : ℕ) :=
  let v := m + m
  let n := labels v ^ 2
  let k := (2 * length v n) ^ d
  let I := Vertex (Fin m)
  let A := Fin (family k v)
  Nonempty (Header n) ∧ Fintype.card (Double v n) ≤ 12000 * v * labels v ^ 6 ∧
  Fintype.card A ≤ 1280000 * k^2 * v^2 + 8 ∧
  ∀ e : Header n, ∃ p : A → Wiring I (Double v n),
    ∀ (K : Type) [Fintype K], Fintype.card K ≤ k → Bank D I A K e p

theorem fixed_host {D m d : ℕ} {G : Vertex (Fin m) → Vertex (Fin m) → Prop}
    (hs : ∀ i j, G i j → G j i) (hc : Across G color)
    (hd : ∀ i, (nb G i).card ≤ 100) (hg : Hard D G)
    (hv : 0 < m+m) (ht : 13 + 9*d ≤ labels (m+m)) : Fixed D m d := by
  let v := m+m
  let n := labels v ^ 2
  let k := (2 * length v n) ^ d
  let h := subdim k v
  have hn : 4 ≤ n := by unfold n v; nlinarith
  have hp : 0 < k := by
    have hu : 0 < slots v n := by unfold slots capacity budget; omega
    unfold k length
    positivity
  have hi : Fintype.card (Vertex (Fin m)) = v := by simp [Vertex,v]
  have hr : h ≤ n := dimension hv ht le_rfl
  have hl : 100*v ≤ 2^labels v := Nat.le_pow_clog (by decide) _
  refine ⟨headers hn,?_,?_,?_⟩
  · rw [double_bits]
    have hb := length_bound hv hn (show 4 ≤ labels v by unfold v;omega) le_rfl
    apply (Nat.mul_le_mul_left 2 hb).trans
    exact le_of_eq (by ring)
  · rw [Fintype.card_fin]; exact family_bound hp hv
  · intro e
    have eh : Fintype.card (Fin h) ≤ Fintype.card (Fin n) := by simpa using hr
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le eh
    have h₀ : 2 * (Fintype.card (Fin k) * 2^Fintype.card (Fin (labels v)) *
        (2^Fintype.card (Fin (labels v))-1)) ≤ 2^Fintype.card (Fin h) := by
      simp only [Fintype.card_fin]
      exact Nat.le_pow_clog (by decide) _
    have hb : 2*capacity (Fintype.card (Vertex (Fin m))) (Fintype.card (Fin n))
        (Fintype.card (Fin (labels v))) (height n) ≤ 2*slots v n := by
      rw [hi,Fintype.card_fin,Fintype.card_fin];exact le_rfl
    have hq : 2 ≤ 2^Fintype.card (Fin (labels v)) := by
      rw [Fintype.card_fin];unfold v at hl ⊢;omega
    have hz : 100*Fintype.card (Vertex (Fin m)) ≤ 2^Fintype.card (Fin (labels v)) :=
      by rwa [hi,Fintype.card_fin]
    have hy : Fintype.card (Fin n) ≤ 2^height n := by
      rw [Fintype.card_fin]; exact Nat.le_pow_clog (by decide) _
    have hp' := bank hs hc hd hg e f hy hb hq hz h₀
    rw [Fintype.card_fin k,Fintype.card_fin h] at hp'
    obtain ⟨p,hp'⟩ := hp'
    exact ⟨p,fun K _ hK => bank_shrink hp' (by rwa [Fintype.card_fin])⟩

theorem fixed_large :
    ∃ D : ℕ, 0 < D ∧ ∀ d : ℕ, ∃ m₀ : ℕ, ∀ m ≥ m₀, Fixed D m d := by
  obtain ⟨D,hD,m₀,h₀⟩ := SkipHosts.all_large
  refine ⟨D,hD,fun d => ⟨m₀+2^(13+9*d),?_⟩⟩
  intro m hm
  obtain ⟨G,hs,hc,hd,hg⟩ := h₀ m ((Nat.le_add_right _ _).trans hm)
  have he : 0 < (2:ℕ)^(13+9*d) := by positivity
  exact fixed_host hs hc hd hg (by omega) (large_label (by omega))

end

end Mettapedia.Combinatorics.WitnessRigidity.PrefixFormula.Scale
