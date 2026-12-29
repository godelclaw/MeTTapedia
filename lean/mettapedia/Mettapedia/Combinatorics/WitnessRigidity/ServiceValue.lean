import Mettapedia.Combinatorics.WitnessRigidity.ServiceBellman

/-!
# An exact Bellman certificate even when the site order is chosen adaptively
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Service
open Finset SpliceMasks
open scoped Classical BigOperators

noncomputable section


variable {I C Z : Type*} {M : (I → Z) → I → C} {S : Finset I} {a x y : I → Z}

variable [Fintype I] [Fintype Z] {w : C → Z → ℚ} {k : ℚ} {V : ℕ → ℚ → ℚ}

structure Bellman (w : C → Z → ℚ) (k : ℚ) (V : ℕ → ℚ → ℚ) : Prop where
  start : ∀ p, V 0 p = max (p-k) 0
  lower : ∀ n p c, V (n+1) p ≤ ∑ z, V n (p * w c z)
  sharp : ∀ n p, ∃ c, V (n+1) p = ∑ z, V n (p * w c z)

theorem Bellman.bound (h : Bellman w k V) (hs : Sequential M S a) (p : ℚ) :
    V S.card p ≤ subbill w M k p S a := by
  induction hs generalizing p with
  | done a => rw [card_empty,h.start,subbill_zero]
  | @step s i hi a c hc _ ih =>
    rw [card_insert_of_notMem hi,subbill_step hi hc]
    exact (h.lower _ _ _).trans (sum_le_sum fun z _ => ih z _)

theorem Bellman.attained (h : Bellman w k V) (s : Finset I) (a : I → Z) (p : ℚ) :
    ∃ M, Sequential M s a ∧ subbill w M k p s a = V s.card p := by
  induction s using Finset.induction_on generalizing a p with
  | empty =>
    obtain ⟨c,_⟩ := h.sharp 0 p
    exact ⟨fun _ _ => c,.done a,by rw [card_empty,h.start,subbill_zero]⟩
  | @insert i s hi ih =>
    obtain ⟨c,hc⟩ := h.sharp s.card p
    choose N hn he using fun z => ih (Function.update a i z) (p * w c z)
    let M (x : I → Z) (j : I) := if j = i then c else N (x i) x j
    have hm (x) (_ : Outside (insert i s) a x) : M x i = c := by simp [M]
    have eq (z x) (hx : Outside s (Function.update a i z) x) (j) (hj : j ∈ s) :
        N z x j = M x j := by
      have hh := ((outside_update hi).mp hx).2
      simp [M,hh,show j ≠ i by rintro rfl; exact hi hj]
    refine ⟨M,.step hi c hm (fun z => (hn z).change (eq z)),?_⟩
    rw [card_insert_of_notMem hi,subbill_step hi hm,hc]
    apply sum_congr rfl
    intro z _
    rw [← subbill_congr (eq z),he]

omit [Fintype I] in
theorem Bellman.optimum (h : Bellman w k V) {n : ℕ} (a : Fin n → Z) :
    (∃ M, Sequential M univ a ∧ bill w M k = V n 1) ∧
      ∀ M, Sequential M univ a → V n 1 ≤ bill w M k := by
  constructor
  · obtain ⟨M,hs,hm⟩ := h.attained univ a 1
    rw [subbill_full,card_univ,Fintype.card_fin] at hm
    exact ⟨_,hs,hm⟩
  intro M hs
  have hh := h.bound hs 1
  rwa [subbill_full,card_univ,Fintype.card_fin] at hh

end

end Mettapedia.Combinatorics.WitnessRigidity.Service
