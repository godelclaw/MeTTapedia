import Mettapedia.Combinatorics.WitnessRigidity.SplicePivot

/-!
# Expanding one site into deterministic response tables
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SpliceMasks
open Finset
open scoped Classical BigOperators

noncomputable section

variable {I C Z E : Type*} [AddCommGroup E]
variable {D : (I → C) → (I → Z) → E} {i : I} {S : Finset I}


def Depends (S : Finset I) (D : (I → C) → (I → Z) → E) :=
  ∀ c x d y, (∀ j ∈ S, c j = d j) → (∀ j ∈ S, x j = y j) → D c x = D d y

omit [AddCommGroup E] in
theorem Depends.pin (h : Depends (insert i S) D) (a : C × Z) :
    Depends S (SpliceMasks.pin D i a) := by
  intro c x d y hc hx
  apply h
  · intro j hj
    by_cases he : j = i
    · simp [he]
    simp [he,hc j ((mem_insert.mp hj).resolve_left he)]
  intro j hj
  by_cases he : j = i
  · simp [he]
  simp [he,hx j ((mem_insert.mp hj).resolve_left he)]

def restrictTo (S : Finset I) (p : I → C → Z) (D : (I → C) → (I → Z) → E)
    (c : I → C) (x : I → Z) :=
  if ∀ j ∉ S, x j = p j (c j) then D c x else 0

def localResponse (z₀ : Z) (a : C × Z) (c : C) := if a.1 = c then a.2 else z₀

theorem restrict_step (hi : i ∉ S) (p : I → C → Z) (g : C → Z)
    (c : I → C) (x : I → Z) :
    restrictTo S (Function.update p i g) D c x =
      if x i = g (c i) then restrictTo (insert i S) p D c x else 0 := by
  have he : (∀ j ∉ S, x j = Function.update p i g j (c j)) ↔
      x i = g (c i) ∧ (∀ j ∉ insert i S, x j = p j (c j)) := by
    constructor
    · intro h
      refine ⟨by simpa using h i hi,fun j hj => ?_⟩
      have hh := not_or.mp (mt mem_insert.mpr hj)
      simpa [hh.1] using h j hh.2
    rintro ⟨hx,h⟩ j hj
    by_cases e : j = i
    · simp [e,hx]
    simp [e,h j (by simp [e,hj])]
  simp only [restrictTo,he,ite_and]

theorem pivot_diff (c₀ : C) (z₀ : Z) (a : C × Z) (c : C) (z : Z) (e : E) :
    pivot c₀ z₀ a c z • e = (if z = localResponse z₀ a c then e else 0) -
      (if a.1 = c₀ then 0 else if z = z₀ then e else 0) := by
  unfold pivot localResponse
  split_ifs <;> solve | simp | (exfalso; grind)

variable [Fintype C] [Fintype Z]

theorem NoSignal.line (h : NoSignal D) (hi : i ∉ S) (p : I → C → Z) (c₀ : C) (z₀ : Z) :
    restrictTo (insert i S) p D = ∑ a : C × Z,
      (restrictTo S (Function.update p i (localResponse z₀ a)) (SpliceMasks.pin D i a) -
      if a.1 = c₀ then 0 else
        restrictTo S (Function.update p i (fun _ => z₀)) (SpliceMasks.pin D i a)) := by
  funext c x
  simp only [Finset.sum_apply,Pi.sub_apply,ite_apply,Pi.zero_apply,restrict_step hi]
  unfold restrictTo
  split
  · rw [h.expand c₀ z₀ i c x]
    simp only [pivot_diff]
  simp

end

end Mettapedia.Combinatorics.WitnessRigidity.SpliceMasks
