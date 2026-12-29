import Mettapedia.Combinatorics.WitnessRigidity.ServiceSaturation

/-!
# A capacity test with ties is a closure problem on offers
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Service
open Finset FiniteCoupling
open scoped Classical BigOperators

noncomputable section


variable {X Z Y : Type*} [Fintype X] [Fintype Z] [Preorder Y]
variable {d : X → Y} {s : Z → Y} {p q : ℕ} {u v : Finset X}
variable {r : X → ℚ} {w : Z → ℚ}
variable {Y' : Type*} [Preorder Y'] {d' : X → Y'} {s' : Z → Y'}
variable {r' : X → ℚ} {w' : Z → ℚ}
variable {P : X → Z → ℚ} {k : ℚ}

def Arrow (P : X → Z → ℚ) (d' : X → Y') (s' : Z → Y') (z t : Z) :=
  ∃ x, 0 < P x z ∧ d' x ≤ s' t

def Closed (P : X → Z → ℚ) (d' : X → Y') (s' : Z → Y') (w : Z → ℚ)
    (k : ℚ) (v : Finset Z) :=
  high w k ⊆ v ∧ (∀ z ∈ v, k ≤ w z) ∧ ∀ z ∈ v, ∀ t, Arrow P d' s' z t → t ∈ v

theorem Profile.closed (h : Profile d s r w) (ha : Allocation d s w P)
    (he : Extends d s d' s') (h' : Profile d' s' r' w')
    (hk : 0 ≤ k) (hn : excess w k ≤ excess w' k) :
    ∃ v, Closed P d' s' w k v := by
  let u := high r' k
  let v := access d' s' u
  have hs : access d s u ⊆ v := he.subset u
  have hl : loss d' s' k u ≤ loss d s k u := by unfold loss; gcongr
  have ht := (h'.attains hk).symm.trans_le (hl.trans (h.upper _ _))
  have hc := h.cut k _ _ hs ((h'.attains hk).trans (le_antisymm ht hn))
  refine ⟨v,hc.2.1,hc.2.2.1,?_⟩
  have hp := (ha.saturation u v (fun x hx z hz =>
    hs (mem_access.mpr ⟨x,hx,ha.support x z hz⟩))).mp hc.2.2.2
  rintro z hz t ⟨x,hxz,hxt⟩
  exact mem_access.mpr ⟨x,hp z hz x hxz,hxt⟩

omit [Fintype X] in
theorem Closed.value {v : Finset Z} (hc : Closed P d' s' w k v) :
    excess w k = (∑ z ∈ v, w z) - k*v.card := by
  have he : ∑ z ∈ v, max (w z-k) 0 = excess w k := by
    apply sum_subset (subset_univ _)
    intro z _ hz
    exact max_eq_right (sub_nonpos.mpr (not_lt.mp fun hh =>
      hz (hc.1 (mem_filter.mpr ⟨mem_univ _,hh⟩))))
  have hh (z) (hz : z ∈ v) : max (w z-k) 0 = w z-k :=
    max_eq_left (sub_nonneg.mpr (hc.2.1 z hz))
  rw [← he,sum_congr rfl hh,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_comm k]

theorem Closed.bound {v : Finset Z} (hc : Closed P d' s' w k v) (ha : Allocation d s w P)
    (he : Extends d s d' s') (h' : Profile d' s' r' w') (hk : 0 ≤ k) :
    excess w k ≤ excess w' k := by
  let u := univ.filter (fun x => ∃ z ∈ v, 0 < P x z)
  have hs : access d' s' u ⊆ v := by
    intro t ht
    obtain ⟨x,hx,hxt⟩ := mem_access.mp ht
    obtain ⟨z,hz,hxz⟩ := (mem_filter.mp hx).2
    exact hc.2.2 z hz t ⟨x,hxz,hxt⟩
  have ht := (ha.saturation u v (fun x hx z hz =>
    hs (mem_access.mpr ⟨x,hx,he x z (ha.support x z hz)⟩))).mpr
      (fun z hz x hx => mem_filter.mpr ⟨mem_univ _,z,hz,hx⟩)
  apply le_trans _ (h'.upper k u)
  rw [hc.value,← ht,loss]
  gcongr

end

end Mettapedia.Combinatorics.WitnessRigidity.Service
