import Mettapedia.Combinatorics.WitnessRigidity.ServicePlacement

/-!
# Exact edit budgets and localized optimal policies
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Service
open Finset FiniteCoupling
open scoped Classical BigOperators

noncomputable section


variable {Z : Type*} {n : ℕ} {a b : Fin n → Z} {k : ℚ} {w : Z → ℚ}
variable {A B : Z → Z → Prop} {E : Fin n → Finset Z}

variable [Fintype Z] {m : ℕ}

def Affordable (A B : Z → Z → Prop) (w : Z → ℚ) (k : ℚ) (n m : ℕ) :=
  ∃ σ : Policy n Z, (edits σ).card ≤ m ∧ Drops A B w k σ

def LocalCost (A B : Z → Z → Prop) (w : Z → ℚ) (k : ℚ) (n m : ℕ) :=
  ∃ σ : Policy n Z, (edits σ).card ≤ m ∧ Drops A B w k σ ∧ Localized σ

theorem LocalCost.affordable (h : LocalCost A B w k n m) : Affordable A B w k n m := by
  obtain ⟨σ,hσ,hd,_⟩ := h
  exact ⟨σ,hσ,hd⟩

theorem Line.realize (h : Line A B w k n m) (hw : ∀ z, 0 ≤ w z)
    (hw₀ : ∀ z, 0 < w z → A z z) :
    LocalCost A B w k n m := by
  obtain ⟨y,i,L,hL,u,v,hu,hv,hp⟩ := h
  have hk : 0 < k := lt_of_le_of_lt (prod_nonneg fun _ _ => hw _) hv
  exact ⟨lineAt y i L,(line_cost _ _ _).trans hL,
    ⟨Function.update y i u,Function.update y i v,hu,hv,line_path hw hw₀ (hk.trans hu) hp⟩,
    Or.inl ⟨_,_,_,rfl⟩⟩

theorem Corner.realize (h : Corner B w k n) (hw : ∀ z, 0 ≤ w z)
    (hw₀ : ∀ z, 0 < w z → A z z) (hk : 0 < k) (hm : 2 ≤ m) :
    LocalCost A B w k n m := by
  obtain ⟨y,i,j,he,hy,⟨u,hu,hu'⟩,v,hv,hv'⟩ := h
  have hp := hk.trans_eq hy.symm
  have hi := ((atSite_lt hw hp i).mpr hv').trans_eq ((atSite_self _ _ _).trans hy)
  have hj := ((atSite_self w y j).trans hy).symm.trans_lt ((atSite_lt hw hp j).mpr hu')
  exact ⟨bend y i j v,(bend_cost _ _ _ _).trans hm,
    ⟨Function.update y j u,Function.update y i v,hj,hi,
      bend_path hw hw₀ hp hu hv (ne_of_apply_ne _ hv'.ne)⟩,Or.inr ⟨_,_,_,_,he.symm,rfl⟩⟩

theorem realize (hw : ∀ z, 0 ≤ w z) (hw₀ : ∀ z, 0 < w z → A z z) (hk : 0 < k)
    (h : Line A B w k n m ∨ (2 ≤ m ∧ Corner B w k n)) :
    LocalCost A B w k n m :=
  h.elim (fun h => h.realize hw hw₀) fun h => h.2.realize hw hw₀ hk h.1

theorem affordable_iff (hw : ∀ z, 0 ≤ w z) (hm : ∀ u v, A u v → w u ≤ w v)
    (hw₀ : ∀ z, 0 < w z → A z z) (hk : 0 < k) :
    Affordable A B w k n m ↔ Line A B w k n m ∨ (2 ≤ m ∧ Corner B w k n) := by
  refine ⟨?_,fun h => (realize hw hw₀ hk h).affordable⟩
  rintro ⟨σ,hσ,hd⟩
  exact (project hd).cost hw hm ((charge σ).trans hσ)

theorem local_iff (hw : ∀ z, 0 ≤ w z) (hm : ∀ u v, A u v → w u ≤ w v)
    (hw₀ : ∀ z, 0 < w z → A z z) (hk : 0 < k) :
    Affordable A B w k n m ↔ LocalCost A B w k n m :=
  ⟨fun h => realize hw hw₀ hk ((affordable_iff hw hm hw₀ hk).mp h),LocalCost.affordable⟩

theorem pattern_iff (hw : ∀ z, 0 ≤ w z) (hm : ∀ u v, A u v → w u ≤ w v)
    (hw₀ : ∀ z, 0 < w z → A z z) (hk : 0 < k) :
    Affordable A B w k n m ↔
      ∃ E : Fin n → Finset Z, (∑ i, (E i).card) ≤ m ∧ Pattern A B w k E := by
  constructor
  · rintro ⟨σ,hσ,h⟩
    exact ⟨charges σ,(charge σ).trans hσ,project h⟩
  rintro ⟨E,hE,hp⟩
  exact (affordable_iff hw hm hw₀ hk).mpr (hp.cost hw hm hE)

end

end Mettapedia.Combinatorics.WitnessRigidity.Service
