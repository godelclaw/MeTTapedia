import Mettapedia.Combinatorics.WitnessRigidity.AliasGrowthBlock

/-!
# A linear bound for the free program before identifying sites
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AliasGrowth
open Finset CrossRead ResidualMemory
open scoped Classical

noncomputable section

variable {I R L : Type} [Fintype I] [Fintype L]
variable {u : R → Row I} {V : Finset R} {r : R}
variable {S : Finset (Test (R × (I ⊕ L)))}

theorem build (u : R → Row I) (L : Type) [Fintype L] (V : Finset R) :
    ∃ T : Finset (Test (R × (I ⊕ L))), Closed (I := R × (I ⊕ L)) ↑T ∧
      (fun _ => False) ∈ T ∧ verify u L V ∈ T ∧
      T.card ≤ 2 + V.card * ((Fintype.card I + Fintype.card L) * 2) := by
  induction V using Finset.induction_on with
  | empty =>
    let T : Finset (Test (R × (I ⊕ L))) := {fun _ => False,fun _ => True}
    refine ⟨T,?_,by simp [T],?_,?_⟩
    · intro f hf hn
      change f ∈ T at hf
      simp only [T,mem_insert,mem_singleton] at hf
      rcases hf with rfl|rfl <;> exact (hn fun _ _ h => h).elim
    · have he : verify u L ∅ = fun _ => True := by funext x; simp [verify]
      simp [T,he]
    · have hh : T.card ≤ 1+1 := by
        apply le_trans (card_insert_le ..)
        simp
      simpa using hh
  | @insert r V hr ih =>
    obtain ⟨S,hc,hz,hs,hn⟩ := ih
    obtain ⟨T,ht,hd,hf,hk⟩ := add_row hc hz hs hr
    refine ⟨T,hd,ht hz,hf,?_⟩
    rw [card_insert_of_notMem hr,add_mul,one_mul]
    omega

variable [Fintype R]

theorem upper (u : R → Row I) (L : Type) [Fintype L] :
    ∃ (Q : Type) (_ : Fintype Q) (M : SkipProgram.Machine (R × (I ⊕ L)) Q),
      Free M ∧ Wins M = verify u L univ ∧
      Fintype.card Q ≤ 2 + Fintype.card R * ((Fintype.card I + Fintype.card L) * 2) := by
  obtain ⟨T,ht,_,hf,hn⟩ := build u L univ
  obtain ⟨P,_,hp,he⟩ := ht.free hf
  refine ⟨↥(T : Set (Test (R × (I ⊕ L)))),inferInstance,P,hp,he,?_⟩
  rw [← Set.toFinset_card,Finset.toFinset_coe]
  rwa [card_univ] at hn

end

end Mettapedia.Combinatorics.WitnessRigidity.AliasGrowth
