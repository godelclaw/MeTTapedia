import Mettapedia.Combinatorics.WitnessRigidity.FiberMonitorSummary

/-!
# Counting the residuals of an additive observation exactly
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FiberMonitor
open Finset CrossRead SkipProgram ResidualMemory
open scoped Classical

noncomputable section


variable {I Q A : Type} [Fintype I] {G : I → I → Prop} {side : I → Bool}
variable {M : Machine I Q} {q l b r : ℕ} {f g : Test I}

variable {B : Type} {v : I → B} {U V : Finset I} {x y : Bits I} {i : I} {a : B}

variable [AddCancelCommMonoid B]

def forms (v : I → B) (U : Finset I) := univ.image (tally v U)

def feasible (v : I → B) (a : B) (U : Finset I) :=
  (forms v Uᶜ).filter fun b => ∃ c ∈ forms v U, b+c = a

def question (v : I → B) (a : B) (U : Finset I) (b : B) : Test I :=
  fun y => b + tally v U y = a

theorem mem_forms : a ∈ forms v U ↔ ∃ x, tally v U x = a := by
  simp [forms]

theorem mem_feasible {b : B} :
    b ∈ feasible v a U ↔ b ∈ forms v Uᶜ ∧ ∃ x, question v a U b x := by
  simp only [feasible,mem_filter,mem_forms,question]
  exact and_congr_right fun _ =>
    ⟨fun ⟨_,⟨x,hx⟩,he⟩ => ⟨x,hx ▸ he⟩,fun ⟨x,hx⟩ => ⟨_,⟨x,rfl⟩,hx⟩⟩

theorem live_questions (v : I → B) (a : B) (U : Finset I) :
    (menu (cell v a) U).filter (fun f => ∃ y, f y) =
      (feasible v a U).image (question v a U) := by
  ext f
  rw [mem_filter,mem_image,mem_menu]
  constructor
  · rintro ⟨⟨x,rfl⟩,hx⟩
    rw [cell,section_test] at hx ⊢
    exact ⟨_,mem_feasible.mpr ⟨mem_forms.mpr ⟨x,rfl⟩,hx⟩,rfl⟩
  rintro ⟨b,hb,rfl⟩
  obtain ⟨hb,hx⟩ := mem_feasible.mp hb
  obtain ⟨x,rfl⟩ := mem_forms.mp hb
  exact ⟨⟨x,section_test _ _ _ _⟩,hx⟩

theorem count (v : I → B) (a : B) (U : Finset I) :
    ((menu (cell v a) U).filter (fun f => ∃ y, f y)).card = (feasible v a U).card := by
  rw [live_questions]
  apply card_image_of_injOn
  intro b hb c _ he
  obtain ⟨x,hx⟩ := (mem_feasible.mp hb).2
  have hc : question v a U c x := he ▸ hx
  exact add_right_cancel (hx.trans hc.symm)
end

end Mettapedia.Combinatorics.WitnessRigidity.FiberMonitor
