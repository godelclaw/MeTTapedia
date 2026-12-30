import Mettapedia.Combinatorics.WitnessRigidity.FiberReserveRepair

/-!
# Three symbols per reserve site suffice for every cancellative sum
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FiberReserve
open Finset CrossRead SkipProgram ResidualMemory FiberMonitor
open scoped Classical

noncomputable section


variable {I Q B : Type} {M : Machine I Q} {q : Q} {x y : Bits I}
variable {t u b : ℕ} {i j : I} {d : Bool} {f g : Test I} {U V : Finset I}

variable [Fintype I] [AddCancelCommMonoid B] {v : I → B} {a s : B} {S T : Finset I}

abbrev State (v : I → B) (a : B) (S : Finset I) := {r // Good v a S r}

omit [Fintype I] in
theorem ternary (v : I → B) (a : B) (S : Finset I) :
    ∃ code : State v a S → (↥S → Option Bool), Function.Injective code := by
  choose x hx using fun r : State v a S => r.property.2
  let code (r : State v a S) (i : ↥S) :=
    if i.val ∈ r.val.1 then some (x r i) else none
  refine ⟨code,?_⟩
  intro r s he
  have eq (i : I) (hi : i ∈ S) : code r ⟨i,hi⟩ = code s ⟨i,hi⟩ := congrFun he _
  have hh : r.val.1 = s.val.1 := by
    ext i
    by_cases hi : i ∈ S
    · have h := eq i hi
      by_cases hr : i ∈ r.val.1 <;> by_cases hs : i ∈ s.val.1 <;>
        simp [code,hr,hs] at h ⊢
    exact iff_of_false (fun h => hi (r.property.1 h)) (fun h => hi (s.property.1 h))
  have hc : tally v r.val.1 (x r) = tally v s.val.1 (x s) := by
    rw [← hh]
    apply tally_congr
    intro i hi
    have := eq i (r.property.1 hi)
    simpa [code,← hh,hi] using this
  have ht := hx r
  rw [hc] at ht
  exact Subtype.ext (Prod.ext hh (add_right_cancel (ht.trans (hx s).symm)))

omit [Fintype I] in
theorem size (v : I → B) (a : B) (S : Finset I) :
    ∃ _ : Fintype (State v a S), Fintype.card (State v a S) ≤ 3^S.card := by
  obtain ⟨code,hc⟩ := ternary v a S
  let _ := Fintype.ofInjective code hc
  refine ⟨inferInstance,?_⟩
  simpa using Fintype.card_le_of_injective code hc
end

end Mettapedia.Combinatorics.WitnessRigidity.FiberReserve
