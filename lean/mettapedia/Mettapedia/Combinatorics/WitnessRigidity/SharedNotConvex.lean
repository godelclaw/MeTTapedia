import Mettapedia.Combinatorics.WitnessRigidity.SharedNotRead

/-!
# Order convexity for a one-negation test with a rejecting extension
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SharedNot
open Finset InversionBatches
open scoped Classical

variable {X J : Type*}

noncomputable section

variable {I W : Type*} {R : X → W → Prop} {S : Pool X} {k : ℕ}
variable [Preorder X] {P : X → Prop}

def Between (P : X → Prop) : Prop :=
  ∀ ⦃x y z⦄, x ≤ y → y ≤ z → P x → P z → P y

def RejectsAbove (P : X → Prop) : Prop :=
  ∀ x, P x → ∃ y, x ≤ y ∧ ¬ P y

def answer (P : X → Prop) (x : X) (_ : Unit) : Bool := decide (P x)

theorem Between.phases (h : Between P) : Phases (· ≤ ·) (answer P) 2 := by
  let later (x : X) := ∃ z, x ≤ z ∧ P z
  refine ⟨fun x => if later x then 0 else 1, fun _ => by dsimp only; split <;> decide, ?_⟩
  intro x y le
  have hh : later y → later x := fun ⟨z,hz,hp⟩ => ⟨z,le.trans hz,hp⟩
  refine ⟨by dsimp only; split <;> split <;> first | decide | exact absurd (hh (by assumption)) (by assumption),?_⟩
  intro he j
  simp only [answer,Bool.le_iff_imp,decide_eq_true_eq]
  intro hx
  have hu : later x := ⟨_,le_rfl,hx⟩
  have hv : later y := by by_contra hn; simp [hu,hn] at he
  obtain ⟨z,hz,hp⟩ := hv
  exact h le hz hx hp

theorem RejectsAbove.between (h : RejectsAbove P)
    (hu : Phases (· ≤ ·) (answer P) 2) : Between P := by
  obtain ⟨a,ha,hm⟩ := hu
  intro x y z hxy hyz hx hz
  obtain ⟨t,ht,hn⟩ := h _ hz
  have hd : a z ≠ a t := by
    intro he
    have hh := (hm ht).2 he ()
    simp [answer,hz,hn,Bool.le_iff_imp] at hh
  have hl := (hm ht).1
  have hr := (hm hyz).1
  have hs := (hm hxy).1
  have hu := ha t
  have hv := (hm hxy).2 (by omega) ()
  simpa [answer,hx] using Bool.le_iff_imp.mp hv

theorem one_iff [Fintype X] (hs : OrderReads S) (h : RejectsAbove P) :
    Computes (answer P) S 1 ↔ Between P := by
  rw [computes_iff,show Seen S = (· ≤ ·) from hs,pow_one]
  exact ⟨h.between,Between.phases⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.SharedNot
