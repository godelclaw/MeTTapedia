import Mettapedia.Combinatorics.WitnessRigidity.ResidualMemoryProject

/-!
# Charging a split once and sharing both constants
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ResidualMemory
open Finset CrossRead SkipProgram ProbeProjection Replication
open scoped Classical

noncomputable section

variable {I J Q : Type*} {p : Wiring I J} {M : Machine J Q}
variable {i : I} {j : J} {d : Bool} {f : Test I} {g : Test J}
variable {S : Set (Test I)} {T : Set (Test J)} {b k : ℕ}

def Full (S : Set (Test I)) :=
  (fun _ => False) ∈ S ∧ (fun _ => True) ∈ S

theorem Closed.constant [Fintype I] (h : Closed S) (hf : f ∈ S) (x : Bits I) :
    (fun _ => f x) ∈ S := by
  obtain ⟨P,hp,he⟩ := h.program ⟨f,hf⟩
  let e := atState P x (Fintype.card I)
  have he' : e.val x = f x := (hp.eval x _).trans (congrArg (fun z : S => z.val x) he)
  have hc : Flat e.val := hp.stop (hp.free.total x)
  rw [← he',show (fun _ => e.val x) = e.val from
    funext fun _ => propext ⟨hc _ _,hc _ _⟩]
  exact e.property

theorem Closed.full [Fintype I] (h : Closed S) (hf : f ∈ S) (hn : ¬ Flat f) : Full S := by
  unfold Flat at hn
  push Not at hn
  obtain ⟨x,y,hx,hy⟩ := hn
  exact ⟨by simpa only [eq_false hy] using h.constant hf y,
         by simpa only [eq_true hx] using h.constant hf x⟩

theorem Full.project (ht : Full T) (p : Wiring I J) : Full (project p '' T) :=
  ⟨⟨_,ht.1,rfl⟩,⟨_,ht.2,rfl⟩⟩

variable [Fintype I] {U : Set (Test I)}

theorem Full.union (hs : Full S) (hu : Full U) :
    Fintype.card (S ∪ U : Set (Test I)) + 2 ≤ Fintype.card S + Fintype.card U := by
  have hh : ({fun _ => False,fun _ => True} : Finset (Test I)) ⊆ S.toFinset ∩ U.toFinset := by
    intro g hg
    simp only [mem_insert,mem_singleton] at hg
    simp only [mem_inter,Set.mem_toFinset]
    rcases hg with rfl|rfl
    · exact ⟨hs.1,hu.1⟩
    · exact ⟨hs.2,hu.2⟩
  have hd : (fun _ : Bits I => False) ≠ (fun _ => True) := by
    intro h
    have := congrFun h (fun _ => false)
    contradiction
  have he : 2 ≤ (S.toFinset ∩ U.toFinset).card := by
    simpa [hd] using card_le_card hh
  rw [← Set.toFinset_card,← Set.toFinset_card,← Set.toFinset_card,Set.toFinset_union]
  exact (Nat.add_le_add_left he _).trans_eq (card_union_add_card_inter ..)

def Fits (f : Test I) (k : ℕ) :=
  ∃ S : Set (Test I), f ∈ S ∧ Closed S ∧ Full S ∧ Fintype.card S ≤ k+1

theorem glue (ha : Fits (fixBit f i false) k) (hb : Fits (fixBit f i true) k) :
    Fits f (k+k) := by
  obtain ⟨A,hf,hc,he,hn⟩ := ha
  obtain ⟨B,hg,hd,hu,hm⟩ := hb
  by_cases hi : Essential f i
  · refine ⟨insert f (A ∪ B),Set.mem_insert _ _,?_,
      ⟨.inr (.inl he.1),.inr (.inl he.2)⟩,?_⟩
    · rintro g (rfl|hg'|hg') hn'
      · refine ⟨i,hi,?_⟩
        rintro (_|_)
        · exact .inr (.inl hf)
        · exact .inr (.inr hg)
      · obtain ⟨j,hj,h⟩ := hc _ hg' hn'
        exact ⟨j,hj,fun d => .inr (.inl (h d))⟩
      · obtain ⟨j,hj,h⟩ := hd _ hg' hn'
        exact ⟨j,hj,fun d => .inr (.inr (h d))⟩
    have hh := he.union hu
    have count (U : Set (Test I)) (he : U = insert f (A ∪ B)) :
        Fintype.card U ≤ k+k+1 := by
      have hh' : U.toFinset ⊆ insert f (A ∪ B : Set (Test I)).toFinset := by
        intro g hg
        rw [mem_insert,Set.mem_toFinset]
        rwa [Set.mem_toFinset,he,Set.mem_insert_iff] at hg
      rw [← Set.toFinset_card]
      apply ((card_le_card hh').trans (card_insert_le ..)).trans
      rw [Set.toFinset_card]
      omega
    exact count _ rfl
  rw [ignore hi] at hf
  exact ⟨A,hf,hc,he,by omega⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.ResidualMemory
