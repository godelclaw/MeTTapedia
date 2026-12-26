import Mettapedia.Combinatorics.WitnessRigidity.DynamicCover
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Counting by deleting a forbidden configuration

A finite family of tests acts on worlds. Tests are enabled as soon as
their whole support is present. If a failed test costs at most a fraction
`q` after deleting its support, a local inequality gives a lower bound
on the number of worlds passing every test. This is the Rosenfeld
counting argument with counts measured on one common space of worlds.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Profile
open Finset DynamicCover
open scoped Classical

variable {V Ω I : Type*}

theorem growth {f : Finset V → ℝ} {r : ℝ} (hr : 0 ≤ r) {s t : Finset V}
    (sub : s ⊆ t) (step : ∀ a ⊆ t, ∀ v ∈ a, r * f (a.erase v) ≤ f a) :
    r ^ (t.card - s.card) * f s ≤ f t := by
  induction t using Finset.strongInductionOn with
  | _ t ih =>
    by_cases h : s = t
    · simp [h]
    obtain ⟨v, hv, hn⟩ := Finset.exists_of_ssubset (show s ⊂ t from ⟨sub, fun g => h (Subset.antisymm sub g)⟩)
    have hsub := subset_erase.mpr ⟨sub, hn⟩
    have le := ih (t.erase v) (erase_ssubset hv) hsub
      (fun a ha => step a (ha.trans (erase_subset _ _)))
    have eq : t.card - s.card = (t.erase v).card - s.card + 1 := by
      have := card_le_card hsub
      have := card_erase_add_one hv
      omega
    rw [eq, pow_succ', mul_assoc]
    exact (mul_le_mul_of_nonneg_left le hr).trans (step _ Subset.rfl v hv)

structure Tests (V Ω I : Type*) where
  vars : I → Finset V
  bad : I → Ω → Prop

namespace Tests

variable (T : Tests V Ω I)

def Avoid (s : Finset V) (w : Ω) : Prop := ∀ i, T.vars i ⊆ s → ¬T.bad i w

variable [Fintype Ω] [Fintype I]

noncomputable def mass (s : Finset V) : ℝ := hits (T.Avoid s)

omit [Fintype I] in
theorem mass_nonneg (s : Finset V) : 0 ≤ T.mass s := by unfold mass; positivity

theorem loss {s : Finset V} {v : V} :
    T.mass (s.erase v) ≤ T.mass s +
      ∑ i ∈ univ.filter (fun i => T.vars i ⊆ s ∧ v ∈ T.vars i),
        (hits (fun w => T.bad i w ∧ T.Avoid (s \ T.vars i) w) : ℝ) := by
  let J := univ.filter (fun i => T.vars i ⊆ s ∧ v ∈ T.vars i)
  have covers (w : Ω) (h : T.Avoid (s.erase v) w ∧ ¬T.Avoid s w) :
      ∃ i ∈ J, T.bad i w ∧ T.Avoid (s \ T.vars i) w := by
    obtain ⟨h, p⟩ := h
    unfold Avoid at p
    push Not at p
    obtain ⟨i, hi, bi⟩ := p
    have hv : v ∈ T.vars i := by
      by_contra hn
      exact h i (subset_erase.mpr ⟨hi, hn⟩) bi
    refine ⟨i, mem_filter.mpr ⟨mem_univ _, hi, hv⟩, bi, fun j hj => h j (hj.trans ?_)⟩
    exact subset_erase.mpr ⟨sdiff_subset, fun hv' => (mem_sdiff.mp hv').2 hv⟩
  have split : hits (T.Avoid (s.erase v)) ≤ hits (T.Avoid s) +
      hits (fun w => T.Avoid (s.erase v) w ∧ ¬ T.Avoid s w) := by
    simp only [hits_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro w _
    split_ifs <;> first | omega | tauto
  have last := split.trans (Nat.add_le_add_left
    (union_bound J (fun i w => T.bad i w ∧ T.Avoid (s \ T.vars i) w) _ covers) _)
  unfold mass
  exact_mod_cast last

theorem count [Fintype V] {m d : ℕ} {q r : ℝ} (hr : 0 < r) (hq : 0 ≤ q)
    (test : (d : ℝ) * q ≤ (1-r) * r^m)
    (arity : ∀ i, (T.vars i).card = m+1)
    (degree : ∀ v, (univ.filter fun i => v ∈ T.vars i).card ≤ d)
    (localBound : ∀ i s, (hits (fun w => T.bad i w ∧ T.Avoid (s \ T.vars i) w) : ℝ)
      ≤ q * T.mass (s \ T.vars i)) :
    r ^ Fintype.card V * Fintype.card Ω ≤ T.mass univ := by
  have step (s : Finset V) : ∀ v ∈ s, r * T.mass (s.erase v) ≤ T.mass s := by
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      intro v hv
      let J := univ.filter (fun i => T.vars i ⊆ s ∧ v ∈ T.vars i)
      let t := s.erase v
      have bound (i : I) (hi : i ∈ J) :
          r^m * (hits (fun w => T.bad i w ∧ T.Avoid (s \ T.vars i) w) : ℝ)
            ≤ q * T.mass t := by
        obtain ⟨_, sub, mem⟩ := mem_filter.mp hi
        have hsub : s \ T.vars i ⊆ t :=
          subset_erase.mpr ⟨sdiff_subset, fun hv' => (mem_sdiff.mp hv').2 mem⟩
        have card : t.card - (s \ T.vars i).card = m := by
          have := card_le_card sub
          rw [card_sdiff_of_subset sub, arity]
          have c : t.card + 1 = s.card := card_erase_add_one hv
          rw [arity] at this
          omega
        have g := growth (f := T.mass) hr.le hsub (fun a ha =>
          ih a (Finset.ssubset_of_subset_of_ssubset ha (erase_ssubset hv)))
        rw [card] at g
        apply (mul_le_mul_of_nonneg_left (localBound i s) (pow_nonneg hr.le m)).trans
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left g hq
      have card : (J.card : ℝ) ≤ d := by
        exact_mod_cast (card_le_card (show J ⊆ univ.filter (fun i => v ∈ T.vars i) from
          fun i h => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2.2⟩)).trans (degree v)
      have pos := T.mass_nonneg t
      have agg := sum_le_sum bound
      rw [← mul_sum, sum_const, nsmul_eq_mul] at agg
      have b := agg.trans <| calc
        _ ≤ (d : ℝ) * (q * T.mass t) := mul_le_mul_of_nonneg_right card (mul_nonneg hq pos)
        _ ≤ (1-r) * r^m * T.mass t := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right test pos
      have h := mul_le_mul_of_nonneg_left (T.loss (s := s) (v := v)) (pow_nonneg hr.le m)
      apply le_of_mul_le_mul_left _ (pow_pos hr m)
      change r^m * (r * T.mass t) ≤ _
      change r^m * T.mass t ≤ r^m * (T.mass s + ∑ i ∈ J, _) at h
      linarith only [b, h]
  have e : T.mass ∅ = Fintype.card Ω := by
    have hall (w : Ω) : T.Avoid ∅ w := by
      intro i hi
      have h := card_le_card hi
      simp [arity] at h
    simp [mass, hits, hall]
  simpa [e] using growth (f := T.mass) hr.le (empty_subset (univ : Finset V))
    (fun a _ => step a)

end Tests
end Mettapedia.Combinatorics.WitnessRigidity.Profile
