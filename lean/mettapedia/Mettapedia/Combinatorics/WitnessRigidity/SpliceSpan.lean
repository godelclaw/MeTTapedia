import Mettapedia.Combinatorics.WitnessRigidity.SpliceLine

/-!
# Deterministic local responses generate all signed no-signalling tables
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SpliceMasks
open Finset
open scoped Classical BigOperators

noncomputable section

variable {I C Z E : Type*} [Fintype Z] [AddCommGroup E]
variable {D : (I → C) → (I → Z) → E} {i : I} {S : Finset I}


def response (p : I → C → Z) (e : E) (c : I → C) (x : I → Z) :=
  if ∀ j, p j (c j) = x j then e else 0

def signalGroup (I C Z E : Type*) [Fintype Z] [AddCommGroup E] :
    AddSubgroup ((I → C) → (I → Z) → E) where
  carrier := {D | NoSignal D}
  zero_mem' := by simp [NoSignal]
  add_mem' := by
    intro D F hd hf i c x a
    change NoSignal D at hd
    change NoSignal F at hf
    simp [sum_add_distrib,hd i c x a,hf i c x a]
  neg_mem' := by
    intro D hd i c x a
    change NoSignal D at hd
    simp [hd i c x a]

theorem response_signal (p : I → C → Z) (e : E) : NoSignal (response p e) := by
  intro i c x a
  have he (d : I → C) :
      ∑ z, response p e d (Function.update x i z) =
        if ∀ j, j ≠ i → p j (d j) = x j then e else 0 := by
    rw [sum_eq_single (p i (d i))]
    · have h : (∀ j, p j (d j) = Function.update x i (p i (d i)) j) ↔
          (∀ j, j ≠ i → p j (d j) = x j) := by
        constructor
        · intro hh j hj
          simpa [hj] using hh j
        intro hh j
        by_cases hj : j = i
        · simp [hj]
        simp [hj,hh j hj]
      simp only [response,h]
    · intro z _ hz
      exact ite_eq_right (fun h => hz (by simpa using (h i).symm))
    simp
  rw [he,he]
  congr 1
  apply propext
  exact forall_congr' fun j => forall_congr' fun hj => by simp [hj]

variable [Fintype C] [Nonempty C] [Nonempty Z]

theorem NoSignal.generate (h : NoSignal D) (A : AddSubgroup ((I → C) → (I → Z) → E))
    (ha : ∀ p e, response p e ∈ A) (hs : Depends S D) (p : I → C → Z) :
    restrictTo S p D ∈ A := by
  obtain ⟨b⟩ := ‹Nonempty Z›
  obtain ⟨c₀⟩ := ‹Nonempty C›
  induction S using Finset.induction_on generalizing D p with
  | empty =>
    have he : restrictTo ∅ p D = response p (D (fun _ => c₀) (fun _ => b)) := by
      funext c x
      have hh := hs c x (fun _ => c₀) (fun _ => b) (by simp) (by simp)
      simp [restrictTo,response,hh,eq_comm]
    rw [he]
    exact ha _ _
  | @insert i s hi ih =>
    rw [h.line hi p c₀ b]
    apply A.sum_mem
    intro a _
    apply A.sub_mem (ih (h.pin i a) (hs.pin a) _)
    split
    · exact A.zero_mem
    exact ih (h.pin i a) (hs.pin a) _

variable [Fintype I]

theorem NoSignal.mem (h : NoSignal D) (A : AddSubgroup ((I → C) → (I → Z) → E))
    (ha : ∀ p e, response p e ∈ A) : D ∈ A := by
  obtain ⟨b⟩ := ‹Nonempty Z›
  have hs : Depends univ D := by
    intro c x d y hc hx
    rw [show c = d from funext fun i => hc i (mem_univ i),
      show x = y from funext fun i => hx i (mem_univ i)]
  have he : restrictTo univ (fun _ _ => b) D = D := by
    funext c x
    simp [restrictTo]
  exact he ▸ h.generate A ha hs (fun _ _ => b)

theorem signal_span :
    signalGroup I C Z E =
      AddSubgroup.closure {D | ∃ p e, D = response p e} := by
  apply le_antisymm
  · intro D hd
    exact NoSignal.mem hd _ fun p e => AddSubgroup.subset_closure ⟨p,e,rfl⟩
  apply (AddSubgroup.closure_le _).mpr
  rintro D ⟨p,e,rfl⟩
  exact response_signal p e

end

end Mettapedia.Combinatorics.WitnessRigidity.SpliceMasks
