import Mettapedia.Combinatorics.WitnessRigidity.ServiceGapConflict

/-!
# The sharp integral service value from a finite conflict certificate
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ServiceGap
open Finset Service SpliceMasks ServiceChoice
open scoped Classical BigOperators

noncomputable section


variable {M : Rule 3}

theorem inevitable (h : Separated M) : ∃ t, used M t ∧ 14 ≤ onTile penalty t := by
  by_contra! hsmall
  have hd : used M last := by
    obtain ⟨b,hb⟩ := used_pool h (fun _ _ => 2)
    rw [final_forced b (hsmall _ hb)] at hb
    have he : outcome (fun _ _ => 2) (true,true,true) = last := by
      funext i
      fin_cases i <;> rfl
    rwa [he] at hb
  obtain ⟨b,hb⟩ := used_pool h (fun _ _ => 1)
  obtain ⟨i,j,hij⟩ := pair_conflict b (hsmall _ hb) (used_coexist h hd hb)
  have pick (k : Fin 3) : ∃ e, used M (edge k e) ∧ allowed (mid b) (edge k e) := by
    obtain ⟨e,he⟩ := used_pool h (fun l c => if c then (if l = k then 0 else 2) else 1)
    exact ⟨e,he,hsmall _ he,used_coexist h hd he,used_coexist h hb he⟩
  obtain ⟨e,he,ha⟩ := pick i
  obtain ⟨f,hf,hb'⟩ := pick j
  exact hij e f ha hb' (used_coexist h he hf)

theorem slack_total (h : Separated M) : 14 ≤ ∑ x, slack (M x) x := by
  obtain ⟨t,ht,hh⟩ := inevitable h
  let x := fun i => (t i).2
  have he : tile (M x) x = t := by
    change M x = _ at ht
    rw [ht]
    rfl
  refine le_trans ?_ (single_le_sum (f := fun z => slack (M z) z)
    (fun z _ => slack_nonneg _ _) (mem_univ x))
  rw [slack,scoreAt,he]
  exact_mod_cast hh

theorem integral_bound (h : Separated M) : ∑ x, service (M x) x ≤ 1293 := by
  have ht := upper_total h
  simp only [upper_eq,sum_add_distrib] at ht
  linarith only [ht,slack_total h]

def policy (x : Word) : Choice := ![true,high (x 0),(high (x 0) && high (x 1))]

def adjoin {I : Type*} (i : I) (S : Finset I) := insert i S

theorem policy_sequential (a : Word) : Sequential policy univ a := by
  rw [show (univ : Finset (Fin 3)) = adjoin 0 (adjoin 1 (adjoin 2 ∅)) by
    ext k; fin_cases k <;> simp [adjoin]]
  refine Sequential.step (M := policy) (i := 0) (S := adjoin 1 (adjoin 2 ∅)) (by simp [adjoin]) true (fun _ _ => rfl) ?_
  intro u
  refine Sequential.step (M := policy) (i := 1) (S := adjoin 2 ∅) (by simp [adjoin]) (high u) ?_ ?_
  · intro x hx
    have hu : x 0 = u := by simpa using hx 0 (by simp [adjoin])
    change high (x 0) = _
    rw [hu]
  intro v
  refine Sequential.step (M := policy) (i := 2) (S := ∅) (by simp)
    (high u && high v) ?_ (fun _ => .done _)
  intro x hx
  have hu : x 0 = u := by simpa using hx 0 (by simp)
  have hv : x 1 = v := by simpa using hx 1 (by simp)
  change (high (x 0) && high (x 1)) = _
  rw [hu,hv]

theorem policy_cost : ∑ x, service (policy x) x = 1293 := by
  unfold service scoreAt
  rw [fold_eq]
  exact_mod_cast (show fold (fun x => onTile gain (tile (policy x) x)) = 1293 by decide)

end

end Mettapedia.Combinatorics.WitnessRigidity.ServiceGap
