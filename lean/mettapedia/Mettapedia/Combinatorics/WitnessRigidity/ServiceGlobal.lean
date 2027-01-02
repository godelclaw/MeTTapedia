import Mettapedia.Combinatorics.WitnessRigidity.ServiceOptimal

/-!
# Sharing a base edit across all occurrences saves at most one
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Service
open Finset FiniteCoupling
open scoped Classical BigOperators

noncomputable section


variable {Z : Type*} {n : ℕ} {a b : Fin n → Z} {k : ℚ} {w : Z → ℚ}
variable {A B : Z → Z → Prop} {E : Fin n → Finset Z}

variable {m : ℕ}

def GlobalCost (A B : Z → Z → Prop) (w : Z → ℚ) (k : ℚ) (n m : ℕ) :=
  ∃ G : Finset Z, G.card ≤ m ∧ Pattern A B w k (fun _ : Fin n => G)

theorem Pattern.share (hp : Pattern A B w k E) (he : (∑ i, (E i).card) ≤ m) :
    GlobalCost A B w k n m := by
  obtain ⟨a,b,ha,hb,hp⟩ := hp
  exact ⟨univ.biUnion E,card_biUnion_le.trans he,a,b,ha,hb,
    fun i => enlarge_path (subset_biUnion_of_mem E (mem_univ i)) (hp i)⟩

theorem GlobalCost.positive (h : GlobalCost A B w k n m)
    (hw : ∀ z, 0 ≤ w z) (hm : ∀ u v, A u v → w u ≤ w v) : 0 < m := by
  obtain ⟨G,hG,a,b,ha,hb,hp⟩ := h
  by_contra! h
  have he : G = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero (hG.trans h))
  have hl (x y) (ht : pathOn A B G x y) : w x ≤ w y := by
    induction ht with
    | refl => exact le_rfl
    | tail _ ht ih => exact ih.trans (hm _ _ (ht.resolve_right fun h => by simp [he] at h))
  exact ha.not_ge ((prod_le_prod₀ (fun _ _ => hw _) (fun i _ => hl _ _ (hp i))).trans hb.le)

variable [Fintype Z]

theorem Affordable.global (h : Affordable A B w k n m) : GlobalCost A B w k n m := by
  obtain ⟨σ,hσ,hd⟩ := h
  exact (project hd).share ((charge σ).trans hσ)

theorem GlobalCost.local (h : GlobalCost A B w k n m)
    (hw : ∀ z, 0 ≤ w z) (hm : ∀ u v, A u v → w u ≤ w v)
    (hw₀ : ∀ z, 0 < w z → A z z) (hk : 0 < k) :
    LocalCost A B w k n (max m 2) := by
  obtain ⟨G,hG,hp⟩ := h
  exact realize hw hw₀ hk (hp.localize hw hm (fun _ => hG.trans (le_max_left _ _))
    (fun _ _ _ _ _ => le_max_right _ _))

theorem shared_iff (hw : ∀ z, 0 ≤ w z) (hm : ∀ u v, A u v → w u ≤ w v)
    (hw₀ : ∀ z, 0 < w z → A z z) (hk : 0 < k) (hm₀ : 2 ≤ m) :
    Affordable A B w k n m ↔ GlobalCost A B w k n m := by
  refine ⟨Affordable.global,fun h => ?_⟩
  simpa [max_eq_left hm₀] using (h.local hw hm hw₀ hk).affordable

theorem GlobalCost.one_more (h : GlobalCost A B w k n m)
    (hw : ∀ z, 0 ≤ w z) (hm : ∀ u v, A u v → w u ≤ w v)
    (hw₀ : ∀ z, 0 < w z → A z z) (hk : 0 < k) :
    Affordable A B w k n (m+1) := by
  obtain ⟨σ,hσ,hd⟩ := (h.local hw hm hw₀ hk).affordable
  have := h.positive hw hm
  exact ⟨σ,by omega,hd⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.Service
