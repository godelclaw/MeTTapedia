import Mettapedia.Combinatorics.WitnessRigidity.ArraySpreadAsymptotic

/-!
# The curve for capped binary tests and for equivalent term counts
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArraySpread
open Finset Module
open scoped Classical

noncomputable section

variable {I J K : Type} {S T U V W X Y : Finset J} {i j : I} {x y : J}
variable {d n m t k r a b h l q p u v s : ℕ} {G H A B : Finset I} {Z F : I → Finset J}


open Real Filter Topology
variable {x y a c α β D C : ℝ} {M N W : ℕ → ℕ} {X Y : ℕ → ℝ}


open TwoFamilies

variable [Fintype I]

theorem array_demand {V : Finset (Finset I)} (h : ArrayCovers V 2)
    (hw : ∀ S ∈ V, S.card ≤ u) : Demand (Fintype.card I) V.card u := by
  have hh : Meeting univ (column V) := by
    intro i _ j _
    obtain ⟨S,hs,hx,_⟩ := h {i,j} ∅ (by simp) (by
      have := card_insert_le i ({j} : Finset I)
      simpa using this)
    exact ⟨⟨_,hs⟩,column_mem.mpr (hx (by simp)),column_mem.mpr (hx (by simp))⟩
  have hi : Set.InjOn (column V) (univ : Finset I) := by
    intro i _ j _ he
    by_contra hn
    obtain ⟨r,hi,hj⟩ := h.bits hn True False
    exact (hj.mp (he ▸ hi.mpr trivial)).elim
  have he := demand hi hh (fun x => (column_degree V x).le.trans (hw _ x.property))
  simpa only [card_univ,Fintype.card_coe] using he

theorem min_demand (hi : 2 ≤ Fintype.card I) (hw : 2 ≤ u) :
    Demand (Fintype.card I) (arrayMinimum I u) u := by
  obtain ⟨V,hv,he,hc⟩ := array_min hi hw
  rw [← he]
  exact array_demand hv hc

theorem term_demand [Fintype J] {k : ℕ} {V : Finset (Finset I)} (hj : Fintype.card J = k+2)
    (hi : 2 ≤ Fintype.card I) (h : ArrayCovers V 2) (hu : 2 ≤ u)
    {D : Finset (Finset (I ⊕ I × J))} (he : Agrees (code J V) D 2)
    (hw : ∀ E ∈ D, E.card ≤ Fintype.card I + u*(k+1)+k) :
    Demand (Fintype.card I) D.card u :=
  (min_demand hi hu).mono (by omega) ((weighted_two_iff hj hi h hu _).mp ⟨D,he,le_rfl,hw⟩)

def optimum (n u : ℕ) := density n (arrayMinimum (Fin n) u) u

theorem lower (ha : 0 ≤ α) (h : C < curve α)
    (hx : Tendsto (fun i => ratio (N i) (W i)) atTop atTop)
    (hl : Tendsto (fun i => intensity (N i) (W i)) atTop (𝓝 α))
    (hf : ∀ᶠ i in atTop, 2 ≤ N i ∧ 2 ≤ W i) :
    ∀ᶠ i in atTop, C < optimum (N i) (W i) := by
  apply sequence ha h hx hl
  filter_upwards [hf] with i hi
  obtain ⟨hn,hw⟩ := hi
  refine ⟨by omega,by omega,?_⟩
  simpa using min_demand (I := Fin (N i)) (by simpa) hw

theorem golden (h : C < (1+√5)/2)
    (hx : Tendsto (fun i => ratio (N i) (W i)) atTop atTop)
    (hl : Tendsto (fun i => intensity (N i) (W i)) atTop (𝓝 1))
    (hf : ∀ᶠ i in atTop, 2 ≤ N i ∧ 2 ≤ W i) :
    ∀ᶠ i in atTop, C < optimum (N i) (W i) := by
  apply lower (by norm_num : (0:ℝ) ≤ 1) _ hx hl hf
  norm_num [curve]
  exact h

end

end Mettapedia.Combinatorics.WitnessRigidity.ArraySpread
