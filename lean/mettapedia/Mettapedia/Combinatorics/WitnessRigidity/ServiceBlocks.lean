import Mettapedia.Combinatorics.WitnessRigidity.ServiceValue

/-!
# Product rewards on disjoint blocks with arbitrary interleaving
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Service
open Finset
open scoped Classical BigOperators

noncomputable section

variable {I C Z J : Type*} [Fintype I] [Fintype Z] [Fintype J]
variable {M : (I → Z) → I → C} {S : Finset I} {a : I → Z} {i : I} {c : C}
variable {o : I → J} {w : J → C → Z → ℚ} {g : J → ℚ → ℚ} {p : J → ℚ}

def sites (o : I → J) (S : Finset I) (j : J) := S.filter fun r => o r = j

def advance (w : J → C → Z → ℚ) (p : J → ℚ) (j : J) (c : C) (z : Z) :=
  Function.update p j (p j * w j c z)

def reward (o : I → J) (w : J → C → Z → ℚ) (g : J → ℚ → ℚ)
    (M : (I → Z) → I → C) (S : Finset I) (a : I → Z) (p : J → ℚ) :=
  ∑ x ∈ univ.filter (Outside S a), ∏ j,
    g j (p j * ∏ r ∈ sites o S j, w j (M x r) (x r))

theorem reward_zero (o : I → J) (w : J → C → Z → ℚ) (g : J → ℚ → ℚ)
    (M : (I → Z) → I → C) (a : I → Z) (p : J → ℚ) :
    reward o w g M ∅ a p = ∏ j, g j (p j) := by
  have he : univ.filter (Outside ∅ a) = {a} := by
    ext x
    simp [Outside,funext_iff]
  simp [reward,he,sites]

theorem reward_step (hi : i ∉ S)
    (hc : ∀ x, Outside (insert i S) a x → M x i = c) :
    reward o w g M (insert i S) a p =
      ∑ z, reward o w g M S (Function.update a i z) (advance w p (o i) c z) := by
  unfold reward
  rw [← sum_fiberwise _ (fun x : I → Z => x i)]
  apply sum_congr rfl
  intro z _
  have hf : (univ.filter (Outside (insert i S) a)).filter (fun x => x i = z) =
      univ.filter (Outside S (Function.update a i z)) := by
    ext x
    simp [outside_update hi]
  rw [hf]
  apply sum_congr rfl
  intro x hx
  obtain ⟨hl,hr⟩ := (outside_update hi).mp (mem_filter.mp hx).2
  apply prod_congr rfl
  intro j _
  by_cases e : j = o i
  · subst j
    simp [sites,filter_insert,hi,hc _ hl,hr,advance,mul_assoc]
  simp [sites,filter_insert,e,Ne.symm e,advance]

theorem reward_congr {N : (I → Z) → I → C}
    (he : ∀ x, Outside S a x → ∀ i ∈ S, M x i = N x i) :
    reward o w g M S a p = reward o w g N S a p := by
  apply sum_congr rfl
  intro x hx
  apply prod_congr rfl
  intro j _
  have hh (r) (hr : r ∈ sites o S j) : w j (M x r) (x r) = w j (N x r) (x r) := by
    rw [he x (mem_filter.mp hx).2 r (mem_filter.mp hr).1]
  rw [prod_congr rfl hh]

end

end Mettapedia.Combinatorics.WitnessRigidity.Service
