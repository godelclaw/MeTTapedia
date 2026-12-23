import Mettapedia.QuantumTheory.YangMills.CenteredDefect

/-!
# Transport along a coordinate layer

Given the tangential coordinates of a terminal defect, count the possible
tangential coordinates of its ancestors. Transverse positions are summed
with their input weights. The estimate allows independent laws, labels and
boundary data even within the same slice. Only the cost of a failed
propagation test grows with the length of the window.
-/

set_option autoImplicit false
noncomputable section

open Finset MeasureTheory
open scoped Classical

namespace Mettapedia.QuantumTheory.YangMills.CenteredDefect
open CenteredConnectors Mettapedia.ProbabilityTheory.BoundaryPropagation

variable {d : ℕ}

/-- A slice fixes the listed coordinates. -/
def slice (J : Fin d → Axis) (v : Site) : Fin d → ℤ := v ∘ J

/-- Count using only the allowed digit positions. Distinct trajectories
with the same projected digits and terminal slice cannot produce distinct
input slices. -/
theorem count_slices (k N : ℕ) (J : Fin d → Axis) (w : Fin d → ℤ)
    (S : Finset Site) (D : Finset ℕ)
    (hs : ∀ v ∈ S, ∃ z, Address k z ∧ z 0 = v ∧ slice J (z N) = w ∧
      ∀ i < N, i ∉ D → slice J (digit k z i) = 0) :
    #(S.image (slice J)) ≤ ((2*k+1)^d)^#D := by
  have hex (u : Fin d → ℤ) (hu : u ∈ S.image (slice J)) :
      ∃ z, Address k z ∧ slice J (z 0) = u ∧ slice J (z N) = w ∧
        ∀ i < N, i ∉ D → slice J (digit k z i) = 0 := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
    obtain ⟨z,hz,h0,hn,hd⟩ := hs v hv
    exact ⟨z,hz,congrArg (slice J) h0,hn,hd⟩
  choose! z hz h0 hn hd using hex
  let digits : Finset (Fin d → ℤ) := Fintype.piFinset fun _ => Icc (-(k:ℤ)) k
  let words : Finset (D → Fin d → ℤ) := Fintype.piFinset fun _ => digits
  have hw : #words = ((2*k+1)^d)^#D := by
    have hc : #(Icc (-(k:ℤ)) k) = 2*k+1 := by rw [Int.card_Icc]; omega
    simp [words, digits, Fintype.card_piFinset, hc]
  rw [← hw]
  refine card_le_card_of_injOn (fun u (i : D) => slice J (digit k (z u) i.val)) ?_ ?_
  · intro u hu
    exact Fintype.mem_piFinset.mpr fun i => Fintype.mem_piFinset.mpr fun j =>
      mem_Icc.mpr (mem_tile.mp (hz u hu i.val) (J j))
  intro u hu v hv he
  have eq (i : ℕ) (hi : i ≤ N) : slice J (z u i) = slice J (z v i) := by
    induction hi using Nat.decreasingInduction with
    | self => exact (hn u hu).trans (hn v hv).symm
    | of_succ i hi ih =>
      have h : slice J (digit k (z u) i) = slice J (digit k (z v) i) := by
        by_cases ht : i ∈ D
        · exact congrFun he ⟨i,ht⟩
        · rw [hd u hu i hi ht, hd v hv i hi ht]
      funext a
      have ha := congrFun h a
      have hb := congrFun ih a
      simp only [slice, Function.comp_apply, digit] at ha hb ⊢
      rw [hb] at ha
      omega
  exact (h0 u hu).symm.trans ((eq 0 (Nat.zero_le _)).trans (h0 v hv))

private lemma end_digits (B N K : ℕ) :
    #(range (B+4*(K+1)) ∪ (range K).image (fun i => N-1-i)) ≤ B+4*(K+1)+K := by
  apply (card_union_le _ _).trans
  exact Nat.add_le_add (card_range _).le (card_image_le.trans (card_range _).le)

/-- Only the end digits of a surviving ancestor can contribute. Its box,
fields, error and constants need not agree with those of any other ancestor. -/
theorem surviving_slices (k B N K : ℕ) (J : Fin d → Axis) (w : Fin d → ℤ)
    (S : Finset Site)
    (hs : ∀ v ∈ S, ∃ (x y z : ℕ → Site) (a h : ℕ → ℝ) (C A δ ε : ℝ),
      Evolution k B N x y z a h C A ε ∧ Margin A δ ε K ∧
      δ*A^4 < size C (a N) (h N) ∧ z 0 = v ∧ slice J (z N) = w) :
    #(S.image (slice J)) ≤ ((2*k+1)^d)^(B+4*(K+1)+K) := by
  refine (count_slices k N J w S
    (range (B+4*(K+1)) ∪ (range K).image (fun i => N-1-i)) ?_).trans
    (Nat.pow_le_pow_right (by positivity) (end_digits B N K))
  intro v hv
  obtain ⟨x,y,z,a,h,C,A,δ,ε,he,hm,ht,h0,hn⟩ := hs v hv
  refine ⟨z,he.addr,h0,hn,?_⟩
  intro i hi hx
  have hl : B+4*(K+1) ≤ i :=
    le_of_not_gt fun h => hx (mem_union_left _ (mem_range.mpr h))
  have hr : i + (K+1) ≤ N := by
    by_contra hlo
    exact hx (mem_union_right _ (mem_image.mpr
      ⟨N-1-i,mem_range.mpr (by omega),by omega⟩))
  rw [he.middle_zero hm ht hl hr]
  rfl

/-- Sum over a subset of a terminal layer using a uniform input slice budget. -/
theorem sum_slices {α : Type*} [DecidableEq α] (S : Finset Site) (r : Site → α)
    (m : Site → ℝ) {M : ℝ} (hm : ∀ t, ∑ v ∈ S with r v = t, m v ≤ M) :
    ∑ v ∈ S, m v ≤ M * #(S.image r) := by
  have ht (v : Site) (hv : v ∈ S) : r v ∈ S.image r := mem_image_of_mem r hv
  rw [← sum_fiberwise_of_maps_to ht m, mul_comm, ← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun t _ => hm t

/-- The factor on a regular singleton before the per-site contraction. -/
theorem sum_all_slices (k N : ℕ) (J : Fin d → Axis) (w : Fin d → ℤ)
    (S : Finset Site) (m : Site → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hm : ∀ t, ∑ v ∈ S with slice J v = t, m v ≤ M)
    (hs : ∀ v ∈ S, ∃ z, Address k z ∧ z 0 = v ∧ slice J (z N) = w) :
    ∑ v ∈ S, m v ≤ M * ((2*(k:ℝ)+1)^d)^N := by
  apply (sum_slices S (slice J) m hm).trans
  apply mul_le_mul_of_nonneg_left _ hM
  have hc := count_slices k N J w S (range N) fun v hv => by
    obtain ⟨z,hz,h0,hn⟩ := hs v hv
    exact ⟨z,hz,h0,hn,fun i hi hi' => (hi' (mem_range.mpr hi)).elim⟩
  rw [card_range] at hc
  exact_mod_cast hc

/-- The terminal slice is fixed but the terminal site may depend even on
the draw. The full inverse slice count is charged only at rate 1-p. -/
theorem slice_after_transport {I E X : Type*} [MeasurableSpace X] (k B N K : ℕ)
    (J : Fin d → Axis) (w : Fin d → ℤ) (S : Finset Site) (T : Site → Finset I)
    (μ : Site → I → E → Measure X) [∀ v l e, IsFiniteMeasure (μ v l e)]
    (R : Site → I → E → X → X → Prop) (U : Site → I → E → Set X)
    (e : Site → I → E) (f : Site → I → X → ℝ)
    (m : Site → I → ℝ) {M p : ℝ} (hM : 0 ≤ M) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (h0 : ∀ v ∈ S, 0 ≤ ∑ l ∈ T v, m v l)
    (hm : ∀ t, ∑ v ∈ S with slice J v = t, ∑ l ∈ T v, m v l ≤ M)
    (hs : ∀ v ∈ S, ∃ z, Address k z ∧ z 0 = v ∧ slice J (z N) = w)
    (hb : ∀ v ∈ S, ∀ l ∈ T v, Bound (μ v l) (R v l) (U v l) (m v l) p)
    (ht : ∀ v ∈ S, ∀ l ∈ T v, Test (R v l (e v l)) (f v l))
    (hw : ∀ v ∈ S, ∀ l ∈ T v, ∀ u ∈ U v l (e v l), 0 < f v l u →
      ∃ (x y z : ℕ → Site) (a h : ℕ → ℝ) (C A δ ε : ℝ),
      Evolution k B N x y z a h C A ε ∧ Margin A δ ε K ∧
      δ*A^4 < size C (a N) (h N) ∧ z 0 = v ∧ slice J (z N) = w) :
    (∑ v ∈ S, ∑ l ∈ T v, ∫ u, f v l u ∂μ v l (e v l)) ≤
      M * (p * ((2*(k:ℝ)+1)^d)^(B+4*(K+1)+K) + (1-p) * ((2*(k:ℝ)+1)^d)^N) := by
  let Q (v : Site) := ∃ l ∈ T v, ∃ u ∈ U v l (e v l), 0 < f v l u
  let a (v : Site) := ∑ l ∈ T v, m v l
  have hc := surviving_slices k B N K J w (S.filter Q) fun v hv => by
    obtain ⟨h, l, hl, u, hu, hu'⟩ := mem_filter.mp hv
    exact hw v h l hl u hu hu'
  have hu : ∑ v ∈ S.filter Q, a v ≤ M * ((2*(k:ℝ)+1)^d)^(B+4*(K+1)+K) := by
    refine (sum_slices _ (slice J) a (M := M) ?_).trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hc) hM)
    intro t
    refine le_trans ?_ (hm t)
    exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter (fun v => slice J v = t) (filter_subset Q S))
      fun v hv _ => h0 v (mem_filter.mp hv).1
  have ha := sum_all_slices k N J w S a hM hm hs
  have hv (v : Site) (h : v ∈ S) :
      (∑ l ∈ T v, ∫ u, f v l u ∂μ v l (e v l)) ≤
        (if Q v then a v * p else 0) + a v * (1-p) := by
    by_cases hq : Q v
    · rw [ite_eq_left hq, ← mul_add, add_sub_cancel, mul_one]
      refine sum_le_sum (fun l hl => ?_)
      simpa using hb v h l hl (e v l) _ (ht v h l hl) 0 ⟨le_rfl, zero_le_one⟩
        (fun u _ => by simpa using (ht v h l hl).le u)
    · rw [ite_eq_right hq, zero_add]
      unfold a
      rw [sum_mul]
      refine sum_le_sum (fun l hl => ?_)
      have hz (u : X) (hu : u ∈ U v l (e v l)) : f v l u ≤ 1-1 := by
        rw [sub_self]
        exact le_of_not_gt (fun he => hq ⟨l,hl,u,hu,he⟩)
      simpa using hb v h l hl (e v l) _ (ht v h l hl) 1 ⟨zero_le_one, le_rfl⟩ hz
  refine (sum_le_sum hv).trans ?_
  rw [sum_add_distrib, ← sum_filter, ← sum_mul, ← sum_mul]
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_right hu hp.1)
    (mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr hp.2))) ?_
  exact le_of_eq (by ring)

end Mettapedia.QuantumTheory.YangMills.CenteredDefect
