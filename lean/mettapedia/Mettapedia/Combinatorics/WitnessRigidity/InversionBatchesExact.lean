import Mettapedia.Combinatorics.WitnessRigidity.InversionBatchesGroups

/-!
# Exact read cost with a bounded number of shared negations per batch

Only transmitted bits persist between batches. Within each batch all
outputs can share all negations, and monotone computation is free.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.InversionBatches
open Finset Priced RoundCapacity CoverChoice
open scoped Classical

variable {X Y W V : Type*} {n m k g : ℕ} {R : X → X → Prop}

variable {C : W → X → Prop} {s : Finset W} {H : Set X}
  {allowed : Set X → Prop} {cost : List Batch → Prop}

/-- Input may be any monotone family of live candidates. -/
theorem route (F : X → Finset W) (mono : Respects R F)
    (a : List Batch) (d : Finset W) (fallback : Option W) (size : d.card < budget a) :
    ∃ p : Plan R (Option W), ∀ u, p.path u = a ∧ Returns (F u) d fallback (p.output u) := by
  induction a generalizing d fallback with
  | nil =>
    have e : d = ∅ := card_eq_zero.mp (by simpa using size)
    subst d
    exact ⟨.stop fallback, fun _ => ⟨rfl, .inr ⟨by simp [Hit], rfl⟩⟩⟩
  | cons b a ih =>
    rw [budget_cons] at size
    obtain ⟨q, next, mq, small, ok⟩ := groups (budget_pos a) fallback size
    choose rest spec using fun i => ih (next i).1 (next i).2 (small i).2
    obtain ⟨code, inj, gate⟩ := b.code
    let _ : Nonempty (Fin b.size) := ⟨⟨0, b.pos⟩⟩
    let decode := Function.invFun code
    have correct : Function.LeftInverse decode code := Function.leftInverse_invFun inj
    have feasible := gate.pull (fun u => q (F u)) (R := R) (fun _ _ h => mq (mono h))
    refine ⟨.ask b _ feasible (fun r => rest (decode r)), fun u => ?_⟩
    simp only [Plan.path, Plan.output, correct _, (spec _ u).1]
    exact ⟨True.intro, ok _ _ (spec _ u).2⟩

theorem sufficient (h : ∃ b, cost b ∧ ∃ t ⊆ s, Represents C s t ∧ t.card < budget b) :
    Selects C s allowed cost := by
  obtain ⟨b, hb, t, sub, rep, bound⟩ := h
  have mono : Respects (· ⊆ ·) (eligible C t) := by
    intro U V le w hw
    obtain ⟨inT, x, hx, e⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨inT, x, le hx, e⟩
  obtain ⟨p, ok⟩ := route _ mono b t none bound
  refine ⟨p, fun U _ => ⟨transfer sub rep ?_, (ok U).1.symm ▸ hb⟩⟩
  rcases (ok U).2 with ⟨w, hw, h, out⟩ | ⟨miss, out⟩
  · rw [out]; exact ⟨hw, h⟩
  · rw [out]; exact miss

theorem selects_iff (detect : Detects C s H) (available : ∀ d ⊆ s, allowed (probe C s H d)) :
    Selects C s allowed cost ↔
      ∃ b, cost b ∧ ∃ t ⊆ s, Represents C s t ∧ t.card < budget b :=
  ⟨necessary detect available, sufficient⟩

theorem finite_iff (all : ∀ U : Set X, U.Finite → allowed U) :
    Selects C s allowed cost ↔
      ∃ b, cost b ∧ ∃ t ⊆ s, Represents C s t ∧ t.card < budget b := by
  obtain ⟨h, _, detect⟩ := finite_detection C s
  exact selects_iff detect (fun _ _ => all _ ((finite_toSet h).subset Set.inter_subset_left))

end Mettapedia.Combinatorics.WitnessRigidity.InversionBatches
