import Mettapedia.Combinatorics.WitnessRigidity.ResidualMemoryCount
import Mettapedia.Combinatorics.WitnessRigidity.ResidualMemoryHalt

/-!
# An exact variational characterization of free branching program size
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ResidualMemory
open Finset CrossRead SkipProgram
open scoped Classical

noncomputable section

variable {I Q : Type*} {M : Machine I Q} {q : Q} {x y z : Bits I}
variable {t u b : ℕ} {i j : I} {d : Bool} {f g : Test I} {S : Set (Test I)}

variable {A : Type*} {a : A} {r : Bits I → ℕ → A}

variable [Fintype I]

theorem Closed.free (h : Closed S) (hf : f ∈ S) :
    ∃ P : Machine I S, Reduced P ∧ Free P ∧ Wins P = f := by
  obtain ⟨P,hp,he⟩ := h.program ⟨f,hf⟩
  exact ⟨P,hp,hp.free,hp.correct.trans (congrArg Subtype.val he)⟩

theorem compile (M : Machine I Q) :
    ∃ P : Machine I (bank M), Reduced P ∧ Free P ∧ Wins P = Wins M :=
  (closed M).free (root_mem M)

/-- The three size parameters count all states, including terminals. -/
theorem exact_size {I : Type} [Fintype I] (f : Test I) (b : ℕ) :
    List.TFAE [
      ∃ (Q : Type) (_ : Fintype Q) (M : Machine I Q),
        Wins M = f ∧ Free M ∧ Fintype.card Q ≤ b,
      ∃ (Q : Type) (_ : Fintype Q) (M : Machine I Q),
        Wins M = f ∧ Fintype.card (bank M) ≤ b,
      ∃ S : Set (Test I), f ∈ S ∧ Closed S ∧ Fintype.card S ≤ b] := by
  tfae_have 1 → 2 := by
    rintro ⟨Q,hq,M,rfl,hm,hb⟩
    exact ⟨Q,hq,M,rfl,hm.count.trans hb⟩
  tfae_have 2 → 3 := by
    rintro ⟨Q,_,M,rfl,hb⟩
    exact ⟨bank M,root_mem M,closed M,hb⟩
  tfae_have 3 → 1 := by
    rintro ⟨S,hf,h,hb⟩
    obtain ⟨P,_,hp,he⟩ := h.free hf
    exact ⟨S,inferInstance,P,he,hp,hb⟩
  tfae_finish

theorem Online.compile [Fintype A] (hr : Online M r) (hb : ∀ a, (live M r a).card ≤ b) :
    ∃ (P : Machine I (bank M)), Free P ∧ Wins P = Wins M ∧
      Fintype.card (bank M) ≤ Fintype.card A * 3^b + 1 := by
  obtain ⟨P,_,hp,he⟩ := ResidualMemory.compile M
  exact ⟨P,hp,he,hr.bounded hb⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.ResidualMemory
