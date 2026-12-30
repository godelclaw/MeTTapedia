import Mettapedia.Combinatorics.WitnessRigidity.ResidualMemoryAliases

/-!
# Projecting a whole computation through duplicated input sites
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ResidualMemory
open Finset CrossRead SkipProgram ProbeProjection Replication
open scoped Classical

noncomputable section

variable {I J Q : Type*} {p : Wiring I J} {M : Machine J Q}
variable {i : I} {j : J} {d : Bool} {f : Test I} {g : Test J}
variable {S : Set (Test I)} {T : Set (Test J)} {b k : ℕ}

variable [Fintype I] [Fintype J]

theorem pull (M : Machine J Q) (p : Wiring I J) (hb : (aliases p univ).card ≤ b) :
    ∃ (S : Set (Test I)) (P : Machine I S), Free P ∧ Wins P = project p (Wins M) ∧
      Fintype.card S ≤ (Fintype.card (bank M) - 1) * 2^b + 1 := by
  obtain ⟨S,hf,hs,hn⟩ := projection (closed M) (root_mem M) p hb
  obtain ⟨P,_,hp,he⟩ := hs.free hf
  exact ⟨S,P,hp,he,hn⟩

theorem transfer [Fintype Q] (hm : Free M) (p : Wiring I J)
    (hb : (aliases p univ).card ≤ b) :
    ∃ (S : Set (Test I)) (P : Machine I S), Free P ∧ Wins P = project p (Wins M) ∧
      Fintype.card S ≤ (Fintype.card Q - 1) * 2^b + 1 := by
  obtain ⟨S,P,hp,he,hn⟩ := pull M p hb
  refine ⟨S,P,hp,he,hn.trans ?_⟩
  have := hm.count
  gcongr

theorem no_loss [Fintype Q] (hm : Free M) (p : Wiring I J) (hs : p.Separate univ) :
    ∃ (S : Set (Test I)) (P : Machine I S), Free P ∧ Wins P = project p (Wins M) ∧
      Fintype.card S ≤ Fintype.card Q := by
  obtain ⟨S,P,hp,he,hn⟩ :=
    transfer hm p (b := 0) (by simp [(aliases_empty p _).mpr hs])
  have : Nonempty Q := ⟨M.start⟩
  have := Fintype.card_pos (α := Q)
  simp only [pow_zero,mul_one] at hn
  exact ⟨S,P,hp,he,by omega⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.ResidualMemory
