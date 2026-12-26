import Mettapedia.ProbabilityTheory.BoundarySources

/-!
# Allocating a global lower bound to local factors

A fractional cover of a finite set gives an exact decomposition of an
interaction into energies on its cells and corrections on the original
stencils. A global lower bound pays for every cell energy. Only cells
cutting a stencil contribute to its correction. This allows different
cells to share a common Gaussian reference without paying the entire
global estimate at every cell.
-/

set_option autoImplicit false
noncomputable section

open Finset
open scoped Classical

namespace Mettapedia.ProbabilityTheory.LocalEnergy

open BoundarySources (cuts touches above)

variable {ι J X : Type*} [Fintype ι] [Fintype J]

/-- Every site receives unit total weight. -/
structure Cover (ι J : Type*) [Fintype J] where
  cell : J → Finset ι
  weight : J → ℝ
  nonneg : ∀ j, 0 ≤ weight j
  total : ∀ i, ∑ j with i ∈ cell j, weight j = 1

variable [Zero X] (C : Cover ι J)

def cutMass (S : Finset ι) : ℝ :=
  ∑ j with cuts S (C.cell j), C.weight j

def restrict (B : Finset ι) (x : ι → X) : ι → X :=
  fun i => if i ∈ B then x i else 0

def Reads (F : (ι → X) → ℝ) (S : Finset ι) : Prop :=
  ∀ x y, (∀ a ∈ S, x a = y a) → F x = F y

variable (F : ι → (ι → X) → ℝ)

/-- The entire interaction on one configuration with zero exterior. -/
def piece (j : J) (x : ι → X) : ℝ :=
  C.weight j * ∑ i, F i (restrict (C.cell j) x)

/-- Subtract all cell contributions of this row from the original row. -/
def correction (i : ι) (x : ι → X) : ℝ :=
  F i x - ∑ j, C.weight j * F i (restrict (C.cell j) x)

theorem split_sum (x : ι → X) :
    ∑ i, F i x = ∑ j, piece C F j x + ∑ i, correction C F i x := by
  simp only [piece, correction, mul_sum, sum_sub_distrib]
  rw [sum_comm (s := (univ : Finset J))]
  exact (add_sub_cancel _ _).symm

theorem piece_reads (j : J) : Reads (piece C F j) (C.cell j) := by
  intro x y he
  have h : restrict (C.cell j) x = restrict (C.cell j) y := by
    funext a
    simp only [restrict]
    split
    · exact he _ ‹_›
    · rfl
  simp only [piece, h]

omit [Fintype ι] in
theorem correction_reads {i : ι} {S : Finset ι} (h : Reads (F i) S) :
    Reads (correction C F i) S := by
  intro x y he
  unfold correction
  rw [h x y he]
  congr 1
  refine sum_congr rfl fun j _ => congrArg (C.weight j * ·) (h _ _ ?_)
  intro a ha
  simp only [restrict, he a ha]

variable (E : ι → X → ℝ)

theorem piece_lower {K : ℝ} (hz : ∀ a, E a 0 = 0)
    (h : ∀ x, -(K * ∑ a, E a (x a)) ≤ ∑ i, F i x)
    (j : J) (x : ι → X) :
    -(C.weight j * K * ∑ a ∈ C.cell j, E a (x a)) ≤ piece C F j x := by
  have he : ∑ a, E a (restrict (C.cell j) x a) = ∑ a ∈ C.cell j, E a (x a) := by
    rw [← sum_filter_of_ne (p := fun a => a ∈ C.cell j)]
    · simp [restrict, apply_ite, hz]
    · intro a _ ha
      by_contra hn
      simp [restrict, hn, hz] at ha
  unfold piece
  have hh := mul_le_mul_of_nonneg_left (h (restrict (C.cell j) x)) (C.nonneg j)
  rwa [he, mul_neg, ← mul_assoc] at hh


omit [Fintype ι] in
theorem correction_bound {i : ι} {S : Finset ι} {L : ℝ} (hi : i ∈ S)
    (h : Reads (F i) S) (hL : 0 ≤ L)
    (hz : ∀ a, E a 0 = 0) (hn : ∀ a u, 0 ≤ E a u)
    (hb : ∀ x, |F i x| ≤ L * ∑ a ∈ S, E a (x a)) (x : ι → X) :
    |correction C F i x| ≤ 2 * L * cutMass C S * ∑ a ∈ S, E a (x a) := by
  let f (j : J) := C.weight j *
    ((if i ∈ C.cell j then F i x else 0) - F i (restrict (C.cell j) x))
  have he : correction C F i x = ∑ j, f j := by
    simp only [f, correction, mul_sub, mul_ite, mul_zero, sum_sub_distrib,
      ← sum_filter, ← sum_mul, C.total, one_mul]
  have hzero (j : J) (hj : ¬ cuts S (C.cell j)) : f j = 0 := by
    unfold f
    by_cases ht : touches S (C.cell j)
    · have hsub (a) (ha : a ∈ S) : a ∈ C.cell j :=
        Classical.byContradiction fun hm => hj ⟨ht,a,ha,hm⟩
      rw [ite_eq_left (hsub i hi), h x (restrict (C.cell j) x)
        (fun a ha => by simp [restrict,hsub a ha]), sub_self, mul_zero]
    · have hdis (a) (ha : a ∈ S) : a ∉ C.cell j := fun hm => ht ⟨a,ha,hm⟩
      have h0 := hb 0
      simp only [Pi.zero_apply,hz,sum_const_zero,mul_zero,abs_nonpos_iff] at h0
      rw [ite_eq_right (hdis i hi),h (restrict (C.cell j) x) 0
        (fun a ha => by simp [restrict,hdis a ha]),h0, sub_self,mul_zero]
  rw [he, ← sum_filter_of_ne (p := fun j => cuts S (C.cell j))
    (fun j _ hj => Classical.byContradiction fun h' => hj (hzero j h'))]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  unfold cutMass
  rw [mul_sum (a := 2 * L),sum_mul]
  refine sum_le_sum fun j _ => ?_
  have hsub : |F i (restrict (C.cell j) x)| ≤ L * ∑ a ∈ S, E a (x a) := by
    refine (hb _).trans (mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => ?_) hL)
    by_cases ha : a ∈ C.cell j
    · simp [restrict,ha]
    · simpa [restrict,ha,hz] using hn a (x a)
  have ht : |if i ∈ C.cell j then F i x else 0| ≤ L * ∑ a ∈ S, E a (x a) := by
    split
    · exact hb x
    · simpa using (abs_nonneg _).trans (hb x)
  unfold f
  rw [abs_mul,abs_of_nonneg (C.nonneg j)]
  refine (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add ht hsub))
    (C.nonneg j)).trans ?_
  exact le_of_eq (by ring)


/-- The factor cost for a site shared by many cells is paid just once.
The extra price is proportional to the mass of cuts of each incident row. -/
theorem site_budget {K D δ : ℝ} (S : ι → Finset ι) (L : ι → ℝ)
    (hL : ∀ i, 0 ≤ L i) (hcut : ∀ i, cutMass C (S i) ≤ δ) (hδ : 0 ≤ δ)
    (a : ι) (hD : ∑ i with a ∈ S i, L i ≤ D) :
    (∑ j with a ∈ C.cell j, C.weight j * K) +
        ∑ i with a ∈ S i, 2 * L i * cutMass C (S i) ≤ K + 2 * D * δ := by
  rw [← sum_mul, C.total,one_mul]
  refine add_le_add le_rfl ((sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (hcut i) (mul_nonneg (by norm_num) (hL i))).trans ?_)
  rw [← sum_mul, ← mul_sum]
  exact mul_le_mul_of_nonneg_right (by gcongr) hδ

/-- Thresholding a partition of unity gives cells subordinate to its
supports. The total cut mass on each stencil is at most the sum of
the oscillations of its partition functions there. -/
theorem partition (w lo hi : J → ι → ℝ) (N : ι → Finset ι)
    (hw : ∀ j a, 0 ≤ w j a) (h1 : ∀ a, ∑ j, w j a = 1)
    (hlo : ∀ j i, 0 ≤ lo j i) (hlh : ∀ j i, lo j i ≤ hi j i)
    (hN : ∀ j i a, a ∈ N i → lo j i ≤ w j a ∧ w j a ≤ hi j i) :
    ∃ (s : Finset ℝ) (C : Cover ι (J × ↥s)),
        (∀ k a, a ∈ C.cell k → 0 < w k.1 a) ∧
        ∀ i, cutMass C (N i) ≤ ∑ j, (hi j i - lo j i) := by
  let s := univ.image (Function.uncurry w) ∪ univ.image (Function.uncurry lo)
  have hs : ∀ t ∈ s, 0 ≤ t := by
    intro t ht
    rcases mem_union.mp ht with h | h
    · obtain ⟨⟨j,a⟩,_,rfl⟩ := mem_image.mp h
      exact hw j a
    · obtain ⟨⟨j,a⟩,_,rfl⟩ := mem_image.mp h
      exact hlo j a
  obtain ⟨p,hp,he,hu⟩ := BoundarySources.threshold s hs
  have hew (j a) : ∑ t ∈ s with t ≤ w j a, p t = w j a :=
    he _ (mem_union_left _ (mem_image.mpr ⟨(j,a),mem_univ _,rfl⟩))
  have hel (j i) : ∑ t ∈ s with t ≤ lo j i, p t = lo j i :=
    he _ (mem_union_right _ (mem_image.mpr ⟨(j,i),mem_univ _,rfl⟩))
  let B (j : J) (t : ℝ) := if 0 < t then above (w j) t else ∅
  have hm (j t a) : a ∈ B j t ↔ 0 < t ∧ t ≤ w j a := by
    by_cases h : 0 < t <;> simp [B,h,above]
  have htotal (a) : ∑ k : J × ↥s with a ∈ B k.1 k.2, p k.2 = 1 := by
    rw [sum_filter,Fintype.sum_prod_type, ← h1 a]
    refine sum_congr rfl fun j _ => ?_
    change (∑ t : ↥s, if a ∈ B j t then p t else 0) = w j a
    rw [sum_coe_sort s (fun t => if a ∈ B j t then p t else 0)]
    conv_rhs => rw [← hew j a, sum_filter]
    refine sum_congr rfl fun t ht => ?_
    by_cases ht0 : 0 < t
    · simp [hm,ht0]
    · have h0 : p t = 0 := le_antisymm
        ((single_le_sum (s := s.filter (fun u => u ≤ 0)) (f := p) (fun u hu => hp u (mem_filter.mp hu).1)
          (mem_filter.mpr ⟨ht,le_of_not_gt ht0⟩)).trans (hu 0 le_rfl)) (hp t ht)
      simp [h0]
  let D : Cover ι (J × ↥s) :=
    ⟨fun k => B k.1 k.2, fun k => p k.2,fun k => hp _ k.2.property,htotal⟩
  refine ⟨s,D,fun k a ha => ?_,fun i => ?_⟩
  · have hh := (hm k.1 k.2 a).mp ha
    exact hh.1.trans_le hh.2
  unfold cutMass
  rw [sum_filter,Fintype.sum_prod_type]
  refine sum_le_sum fun j _ => ?_
  change (∑ t : ↥s, if cuts (N i) (B j t) then p t else 0) ≤ hi j i - lo j i
  rw [sum_coe_sort s (fun t => if cuts (N i) (B j t) then p t else 0),le_sub_iff_add_le]
  nth_rw 1 [← hel j i]
  refine le_trans ?_ (hu _ ((hlo j i).trans (hlh j i)))
  rw [sum_filter,sum_filter,← sum_add_distrib]
  refine sum_le_sum fun t ht => ?_
  by_cases hc : cuts (N i) (B j t)
  · obtain ⟨⟨a,ha,ha'⟩,b,hb,hb'⟩ := And.intro hc.1 hc.2
    obtain ⟨ht0,hta⟩ := (hm j t a).mp ha'
    have hth := hta.trans (hN j i a ha).2
    have htl : ¬ t ≤ lo j i := fun e => hb' ((hm j t b).mpr
      ⟨ht0,e.trans (hN j i b hb).1⟩)
    simp [hc,hth,htl]
  · rw [ite_eq_right hc,zero_add]
    by_cases e : t ≤ lo j i
    · simp [e,e.trans (hlh j i)]
    · rw [ite_eq_right e]
      split
      · exact hp _ ht
      · exact le_rfl

/-- A tent function constructs a cover on a homogeneous finite geometry.
The radius of its cells is at most R. The denominator is the common
mass of one tent. -/
theorem metric_cover [PseudoMetricSpace ι] (N : ι → Finset ι)
    {R T Z : ℝ} (hT : 0 ≤ T) (hZ : 0 < Z)
    (htent : ∀ a, ∑ j : ι, max (R - dist j a) 0 = Z)
    (hN : ∀ i a, a ∈ N i → dist a i ≤ T) :
    ∃ (s : Finset ℝ) (C : Cover ι (ι × ↥s)),
        (∀ k a, a ∈ C.cell k → dist k.1 a < R) ∧
        ∀ i, cutMass C (N i) ≤
          #{j : ι | dist j i < R + T} * (2 * T / Z) := by
  let w (j a : ι) := max (R - dist j a) 0 / Z
  let lo (j i : ι) := max (R - dist j i - T) 0 / Z
  let hi (j i : ι) := max (R - dist j i + T) 0 / Z
  have hw (j a) : 0 ≤ w j a := div_nonneg (le_max_right _ _) hZ.le
  have h1 (a) : ∑ j, w j a = 1 := by
    simp only [w,← sum_div,htent,div_self hZ.ne']
  have hlo (j i) : 0 ≤ lo j i := div_nonneg (le_max_right _ _) hZ.le
  have hlh (j i) : lo j i ≤ hi j i := by
    exact div_le_div_of_nonneg_right (max_le_max_right _ (by linarith)) hZ.le
  have hosc (j i a) (ha : a ∈ N i) : lo j i ≤ w j a ∧ w j a ≤ hi j i := by
    have h := hN i a ha
    have h' := dist_triangle j i a
    rw [dist_comm i a] at h'
    have h'' := dist_triangle j a i
    constructor <;> exact div_le_div_of_nonneg_right
      (max_le_max_right _ (by linarith)) hZ.le
  obtain ⟨s,D,hpos,hcut⟩ := partition w lo hi N hw h1 hlo hlh hosc
  refine ⟨s,D,fun k a ha => ?_,fun i => (hcut i).trans ?_⟩
  · have hh := hpos k a ha
    by_contra! h
    simp [w,max_eq_right (sub_nonpos.mpr h)] at hh
  · rw [← nsmul_eq_mul,← sum_const,sum_filter]
    refine sum_le_sum fun j _ => ?_
    unfold hi lo
    rw [← sub_div]
    split
    · refine div_le_div_of_nonneg_right ?_ hZ.le
      grind
    · next h =>
        have e₁ : R - dist j i + T ≤ 0 := by linarith
        have e₂ : R - dist j i - T ≤ 0 := by linarith
        simp [max_eq_right e₁,max_eq_right e₂]

end Mettapedia.ProbabilityTheory.LocalEnergy
