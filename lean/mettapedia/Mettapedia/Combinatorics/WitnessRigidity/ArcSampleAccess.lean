import Mettapedia.Combinatorics.WitnessRigidity.ProbeProjectionBatch
import Mettapedia.Combinatorics.WitnessRigidity.ArcSampleRate

/-!
# At most two nonadaptive physical bit probes per sampled witness
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArcSample
open Finset CrossRead SkipLaw RereadGap FiniteCoupling Isolation ProbeProjection
open scoped Classical

noncomputable section

variable {I K : Type*} [Fintype I] {G : I → I → Prop} {x y : Bits I}
variable {F : K → Finset (Bits I)} {m n : ℕ}


variable {J : Type*} {p : Wiring I J} {R : Bits J → Bits I → Prop}

theorem output_leaves (K : Type*) (l : List (Arc G)) :
    ∃ S : Finset I, S.card ≤ 2*l.length ∧ Wiring.Local (fun x => output K x l) S := by
  induction l with
  | nil => exact ⟨∅,by simp,fun _ _ _ => rfl⟩
  | cons e l ih =>
    obtain ⟨S,hs,hh⟩ := ih
    refine ⟨insert e.val.1 (insert e.val.2 S),?_,?_⟩
    · have h₁ := card_insert_le e.val.2 S
      have h₂ := card_insert_le e.val.1 (insert e.val.2 S)
      rw [List.length_cons]
      omega
    · intro x z he
      have hq : Eluder.answers (solution G) x (endpoints e.val) =
          Eluder.answers (solution G) z (endpoints e.val) := by
        rw [Eluder.answers_eq,hit_iff,hit_iff]
        change (e.val.1,e.val.2) ∈ conflicts G x ↔ (e.val.1,e.val.2) ∈ conflicts G z
        rw [conflict,conflict,he e.val.1 (by simp),he e.val.2 (by simp)]
      change output K x (e::l) = output K z (e::l)
      rw [output,output,ask,QueryTree.run,QueryTree.run,hq]
      split
      · rfl
      exact hh x z (fun _ hi => he _ (mem_insert_of_mem (mem_insert_of_mem hi)))

theorem reads (h : ∀ x y, R (p.bit x) y ↔ solution G x y) (K : Type*) (l : List (Arc G)) :
    p.Batch (fun x => output K x l) (2*l.length) := by
  apply Wiring.batch_iff.mpr
  refine ⟨?_,output_leaves _ _⟩
  intro x z he
  have hh : Eluder.answers (solution G) x = Eluder.answers (solution G) z := by
    funext y
    rw [Eluder.answers_eq,← h,← h,he]
  simp [output,hh]

theorem sampled (h : ∀ x y, R (p.bit x) y ↔ solution G x y)
    (K : Type*) (w : Draws G n) :
    p.Batch (fun x => output K x (scan w)) (2*n) := by
  simpa only [scan,List.length_ofFn] using reads h K (scan w)

end

end Mettapedia.Combinatorics.WitnessRigidity.ArcSample
