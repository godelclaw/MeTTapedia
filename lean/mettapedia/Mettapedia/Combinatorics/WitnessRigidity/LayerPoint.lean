import Mettapedia.Combinatorics.WitnessRigidity.LayerCertificate

/-!
# Exact degree of separating the origin from a Hamming layer

Two independent upper bounds come from a hitting set of coordinates
and an elementary symmetric polynomial. The latter uses the first
positive nonvanishing binomial coefficient in the field. A signed
certificate attains the smaller bound. This is the origin case of
the layer closure problem studied by Srinivasan and Venkitesh.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Observation

variable {X ι K : Type*} [Field K] [Fintype ι] [DecidableEq ι]
  {p : X → Finset ι} {d k r : ℕ}

def origin (K : Type*) [Field K] (p : X → Finset ι) (x : X) : K :=
  if p x = ∅ then 1 else 0

def OnLayer (p : X → Finset ι) (k : ℕ) :=
  ∀ x, p x = ∅ ∨ (p x).card = k

structure FullLayer (p : X → Finset ι) (k : ℕ) : Prop where
  onLayer : OnLayer p k
  zero : ∃ x, p x = ∅
  onto : ∀ s, s.card = k → ∃ x, p x = s

omit [Fintype ι] in
theorem origin_nonzero {x : X} : origin K p x ≠ 0 ↔ p x = ∅ := by
  simp [origin]

omit [Fintype ι] in
theorem origin_binary (K : Type*) [Field K] (p : X → Finset ι) (x : X) :
    origin K p x = 0 ∨ origin K p x = 1 := by
  unfold origin
  split <;> simp

theorem read_binomial (K : Type*) [Field K] (p : X → Finset ι) (r : ℕ) :
    (fun x => ((p x).card.choose r : K)) ∈ power (bits K p) r := by
  have he (x : X) :
      ((p x).card.choose r : K) = ∑ T ∈ univ.powersetCard r, monomial K T (p x) := by
    unfold monomial
    rw [sum_boole]
    have e : ((univ.powersetCard r).filter fun T => T ⊆ p x) = (p x).powersetCard r := by
      ext T
      simp [mem_powersetCard,and_comm]
    rw [e,card_powersetCard]
  rw [funext he]
  exact sum _ (fun T x => monomial K T (p x)) fun T h =>
    power_mono (mem_powersetCard.mp h).2.le (read_monomial K p T)

theorem OnLayer.symmetric (h : OnLayer p k) (hr : 0 < r) (nz : (k.choose r : K) ≠ 0) :
    origin K p ∈ power (bits K p) r := by
  have e : origin K p = fun x => 1 - (k.choose r : K)⁻¹ * ((p x).card.choose r : K) := by
    funext x
    rcases h x with hx|hx
    · simp [origin,hx,Nat.choose_eq_zero_of_lt hr]
    have pos : 0 < k := lt_of_lt_of_le hr (le_of_not_gt (fun hl =>
      nz (by simp [Nat.choose_eq_zero_of_lt hl])))
    have ne : p x ≠ ∅ := by intro a; simp [a] at hx; omega
    simp [origin,hx,ne,nz]
  rw [e]
  exact (power (bits K p) r).sub_mem (constant 1)
    ((power (bits K p) r).smul_mem (k.choose r : K)⁻¹ (read_binomial K p r))

theorem OnLayer.hitting (h : OnLayer p k) (hk : k ≤ Fintype.card ι) (pos : 0 < k) :
    origin K p ∈ power (bits K p) (Fintype.card ι - k + 1) := by
  obtain ⟨A,_,ha⟩ := exists_subset_card_eq
    (show Fintype.card ι - k + 1 ≤ (univ : Finset ι).card by rw [card_univ]; omega)
  have he : origin K p = fun x => ∏ i ∈ A, (1 - bit K i (p x)) := by
    funext x
    rcases h x with hx|hx
    · simp [origin,hx,bit]
    have nd : ¬Disjoint A (p x) := by
      intro dis
      have u := card_le_univ (A ∪ p x)
      rw [card_union_of_disjoint dis] at u
      omega
    obtain ⟨i,hi,hi'⟩ := not_disjoint_iff.mp nd
    have ne : p x ≠ ∅ := ne_empty_of_mem hi'
    rw [origin,ite_eq_right ne]
    exact (prod_eq_zero hi (by simp [bit,hi'])).symm
  have b := product A (fun i x => 1 - bit K i (p x)) (fun _ => 1)
    (fun i _ => (power (bits K p) 1).sub_mem (constant 1) (read_bit K p i))
  rw [he]
  simpa [ha] using b

/-- For the lower bound it suffices to realize all k-sets in one small subcube. -/
theorem InitialZeros.lower (h : InitialZeros K k d) (hk : 0 < k)
    (hz : ∃ x, p x = ∅) {A : Finset ι} (ha : A.card + 1 = k + d)
    (cover : ∀ s ∈ A.powersetCard k, ∃ x, p x = s)
    (read : origin K p ∈ power (bits K p) r) : d ≤ r := by
  apply lower_of_vanishing (h.certificate ha) read _ (fun _ => origin_nonzero)
    (by rw [layerDifference_origin _ hk.ne']; exact neg_ne_zero.mpr one_ne_zero)
  intro s ne
  by_cases b : s = ∅
  · exact b.symm ▸ hz
  exact cover s (by by_contra hn; simp [layerDifference,b,hn] at ne)

theorem FullLayer.origin_power (h : FullLayer p k) (hk : k ≤ Fintype.card ι) (pos : 0 < k) :
    origin K p ∈ power (bits K p) d ↔
      Fintype.card ι - k + 1 ≤ d ∨ ∃ r, 0 < r ∧ r ≤ d ∧ (k.choose r : K) ≠ 0 := by
  constructor
  · intro hm
    by_contra! ng
    obtain ⟨hl,zero⟩ := ng
    obtain ⟨A,_,ha⟩ := exists_subset_card_eq
      (show k + d ≤ (univ : Finset ι).card by rw [card_univ]; omega)
    have z : InitialZeros K k (d+1) := fun r hr hrd => zero r hr (Nat.le_of_lt_succ hrd)
    have b := z.lower pos h.zero (A := A) (by omega)
      (fun s hs => h.onto s (mem_powersetCard.mp hs).2) hm
    omega
  rintro (a|⟨r,b,c,e⟩)
  · exact power_mono a (h.onLayer.hitting hk pos)
  exact power_mono c (h.onLayer.symmetric b e)

theorem FullLayer.exact (h : FullLayer p k) (hk : k ≤ Fintype.card ι) (pos : 0 < k)
    (hr : 0 < r) (z : InitialZeros K k r) (nz : (k.choose r : K) ≠ 0) :
    Exact (bits K p) (origin K p) (min (Fintype.card ι - k + 1) r) := by
  refine ⟨?_,?_,?_⟩
  · obtain ⟨x,hx⟩ := h.zero
    exact Function.ne_iff.mpr ⟨x,origin_nonzero.mpr hx⟩
  · rw [h.origin_power hk pos]
    rcases le_total (Fintype.card ι - k + 1) r with a|a
    · exact Or.inl (le_min le_rfl a)
    exact Or.inr ⟨r,hr,le_min a le_rfl,nz⟩
  intro t ht hm
  obtain ⟨a,b⟩ := lt_min_iff.mp ht
  obtain ⟨s,hs,le,ne⟩ := ((h.origin_power hk pos).mp hm).resolve_left a.not_ge
  exact ne (z s hs (le.trans_lt b))

end Observation

end Mettapedia.Combinatorics.WitnessRigidity
