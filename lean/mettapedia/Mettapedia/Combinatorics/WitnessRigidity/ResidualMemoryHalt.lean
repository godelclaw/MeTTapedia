import Mettapedia.Combinatorics.WitnessRigidity.ResidualMemoryFree

/-!
# From essential probes to terminating read-once programs
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ResidualMemory
open Finset CrossRead SkipProgram
open scoped Classical

noncomputable section

variable {I Q : Type*} {M : Machine I Q} {q : Q} {x y z : Bits I}
variable {t u b : ℕ} {i j : I} {d : Bool} {f g : Test I} {S : Set (Test I)}

variable {P : Machine I S} {e : S}

theorem Reduced.fresh (h : Reduced P) (x : Bits I) (t : ℕ) {i : I}
    (hi : Essential (atState P x t).val i) : i ∉ seen P x t := by
  induction t with
  | zero => simp [seen,SkipProgram.read]
  | succ t ih =>
    rw [following] at hi
    cases he : P.query (atState P x t) with
    | none =>
      rw [show step P x (atState P x t) = atState P x t by simp [step,he]] at hi
      have hh := h.stop he
      obtain ⟨d,hd⟩ := hi
      exact (hd (funext fun _ => propext ⟨hh _ _,hh _ _⟩)).elim
    | some j =>
      rw [show step P x (atState P x t) = P.next (atState P x t) (x j) by
        simp [step,he],(h.ask he).2] at hi
      rw [advance he]
      intro hm
      rcases mem_union.mp hm with hm|hm
      · exact ih (inherited hi) hm
      obtain rfl := mem_singleton.mp hm
      exact fixed _ _ _ hi

theorem Reduced.free (h : Reduced P) : Free P :=
  fun x t _ hq => h.fresh x t (h.ask hq).1

theorem Free.limit (h : Free M) (x : Bits I) (t : ℕ)
    (ht : M.query (atState M x t) ≠ none) : (seen M x t).card = t := by
  induction t with
  | zero => simp [seen,SkipProgram.read]
  | succ t ih =>
    cases he : M.query (atState M x t) with
    | none => exact (ht (by simp [following,step,he])).elim
    | some i =>
      have he' := ih (by simp [he])
      rw [advance he]
      simp [h x t i he,he']

variable [Fintype I]

theorem Free.total (h : Free M) (x : Bits I) :
    M.query (atState M x (Fintype.card I)) = none := by
  cases he : M.query (atState M x (Fintype.card I)) with
  | none => rfl
  | some i =>
    have hh := h.limit x (Fintype.card I) (by simp [he])
    have hv := card_le_univ (seen M x (Fintype.card I+1))
    rw [advance he] at hv
    simp [h x _ i he,hh] at hv

theorem Reduced.correct (h : Reduced P) : Wins P = P.start.val := by
  funext x
  apply propext
  constructor
  · rintro ⟨t,_,hf⟩
    rw [← h.eval x t]
    exact h.final.mp hf x
  intro hx
  have hh := h.free.total x
  refine ⟨_,hh,h.final.mpr fun y => h.stop hh x y ?_⟩
  rwa [h.eval]

end

end Mettapedia.Combinatorics.WitnessRigidity.ResidualMemory
