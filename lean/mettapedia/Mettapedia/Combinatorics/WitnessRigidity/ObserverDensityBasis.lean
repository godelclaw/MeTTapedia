import Mettapedia.Combinatorics.WitnessRigidity.ObserverDensityMenu

/-!
# Exact characterization of complete finite menus of arbitrary nonnegative prices
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ObserverDensity
open Finset DecisionObserver
open scoped Classical

variable {I E A : Type*} [Fintype I] [Fintype E] [Fintype A] [Nonempty A]

noncomputable section

variable {r : E → A → I} {w : E → ℝ} {p ε : I → ℝ} {s : Finset I}
variable {F : Finset (I → ℝ)}

def Complete (r : E → A → I) (w : E → ℝ) (F : Finset (I → ℝ)) :=
  ∀ ε : I → ℝ, (∀ i, 0 ≤ ε i) →
    ((∀ p ∈ F, value (fine r w) univ p ≤
        value (coarse (fine r w) (observe Prod.fst)) univ p + cost univ p ε) ↔
      Transfers (fine r w) (coarse (fine r w) (observe Prod.fst)) ε)

omit [Fintype I] in
theorem scaled (r : E → A → I) (w : E → ℝ) (s : Finset I) {u : ℝ} (hu : 0 < u) :
    damage r w (cut s (fun _ => u)) = u * inside r w s := by
  have he := damage_layer r w (p := fun _ => u) (u := u) (s := s)
    (fun _ => hu.le) (fun _ _ => le_rfl)
  have hz : damage r w (rest s (fun _ => u) u) = 0 := by
    simp [damage,low,rest]
  rwa [hz,zero_add] at he

theorem full_price (ha : Avoid r w) (hw : ∀ e, 0 ≤ w e) (hp : ∀ i, 0 ≤ p i) :
    value (fine r w) univ p ≤
        value (coarse (fine r w) (observe Prod.fst)) univ p + cost univ p ε ↔
      damage r w p ≤ cost univ p ε := by
  rw [price_test ha hw univ hp]
  simp [show cut univ p = p by funext i; simp [cut]]

theorem governs (ha : Avoid r w) (hw : ∀ e, 0 ≤ w e)
    (hF : ∀ p ∈ F, ∀ i, 0 ≤ p i) (h : ∀ s, Linked r w s → ∃ p ∈ F, OnRay s p) :
    Complete r w F := by
  intro ε hε
  refine ⟨?_,fun ht p hp => transfer_iff.mp ht univ p (hF p hp)⟩
  intro hf
  apply (transfer ha hw).mpr
  apply linked_test ha hw hε
  intro t ht
  obtain ⟨p,hp,u,hu,he⟩ := h t ht
  have hh := (full_price ha hw (hF p hp)).mp (hf p hp)
  rw [he,scaled r w t hu,cost_of_cut,cost,← mul_sum] at hh
  exact le_of_mul_le_mul_left hh hu

theorem required (ha : Avoid r w) (hw : ∀ e, 0 ≤ w e)
    (hF : ∀ p ∈ F, ∀ i, 0 ≤ p i) (hs : Linked r w s) (hn : ∀ p ∈ F, ¬ OnRay s p) :
    ∃ ε : I → ℝ, (∀ i, 0 < ε i) ∧
      (∀ p ∈ F, value (fine r w) univ p ≤
        value (coarse (fine r w) (observe Prod.fst)) univ p + cost univ p ε) ∧
      ¬ Transfers (fine r w) (coarse (fine r w) (observe Prod.fst)) ε := by
  obtain ⟨δ,hd,hp,h⟩ := missed (exposed hw hs)
    (card_pos.mp (lt_trans Nat.zero_lt_one hs.1)) hF hn
  exact ⟨δ,hd,fun p he => (full_price ha hw (hF p he)).mpr (hp p he),
    fun ht => h.not_ge ((transfer ha hw).mp ht s)⟩

theorem basis (ha : Avoid r w) (hw : ∀ e, 0 ≤ w e) (hF : ∀ p ∈ F, ∀ i, 0 ≤ p i) :
    Complete r w F ↔ ∀ s, Linked r w s → ∃ p ∈ F, OnRay s p := by
  refine ⟨?_,governs ha hw hF⟩
  intro h s hs
  by_contra! hn
  obtain ⟨ε,hε,hp,ht⟩ := required ha hw hF hs hn
  exact ht ((h ε (fun i => (hε i).le)).mp hp)

end

end Mettapedia.Combinatorics.WitnessRigidity.ObserverDensity
