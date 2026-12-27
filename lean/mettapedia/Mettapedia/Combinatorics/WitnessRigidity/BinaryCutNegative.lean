import Mettapedia.Combinatorics.WitnessRigidity.BinaryCutRejection

/-!
# A maximum fooling set for every rejection column
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BinaryCut
open Finset Matrix JointRank MenuSum
open scoped Classical

variable {I P : Type*} [Fintype I] [DecidableEq I] [Fintype P] [LinearOrder P] [Nonempty P]
  {F : Finset (Finset I)}

noncomputable def demand (blank : ∅ ∈ F) : Option (Message F P) → ↥F × P
  | none => (⟨∅,blank⟩,Classical.arbitrary P)
  | some z => (⟨z.1.val,(mem_erase.mp z.1.property).2⟩,z.2)

omit [Fintype I] [Fintype P] in
theorem prior_iff (blank : ∅ ∈ F) (z : Option (Message F P)) (i : I) (b : P) :
    Prior z i b ↔ i ∈ (demand blank z).1.val ∧ b ≤ (demand blank z).2 := by
  cases z <;> simp [Prior,demand]

theorem boundary (z : Option (Message F P)) :
    ∃ x : Offer P univ, ∀ i b, (i ∈ x.2.val ∧ x.1 i ≤ b) ↔ ¬ Prior z i b := by
  apply profile
  rintro i a b h le ⟨q,e,hi,ok⟩
  exact h ⟨q,e,hi,le.trans ok⟩

theorem no_lower (blank : ∅ ∈ F) {n : ℕ}
    (h : Cover (opposite (service (P := P) (L := univ) (F := F))) n) :
    Fintype.card (Message F P) + 1 ≤ n := by
  choose x eq using fun z : Option (Message F P) => boundary z
  have sub (z w : Option (Message F P)) (h : ¬service (x z) (demand blank w)) :
      ∀ i b, Prior w i b → Prior z i b := by
    intro i b hw
    obtain ⟨hi,le⟩ := (prior_iff blank w i b).mp hw
    by_contra e
    obtain ⟨member,small⟩ := (eq z i b).mpr e
    exact h ⟨i,member,hi,small.trans le⟩
  rw [← Fintype.card_option]
  refine fooling x (demand blank) ?_ ?_ h
  · rintro z ⟨i,a,b,c⟩
    exact (eq _ i _).mp ⟨a,c⟩ ((prior_iff blank _ _ _).mpr ⟨b,le_rfl⟩)
  intro z w a b
  exact prior_ext z w fun i p => ⟨sub _ _ b i p,sub _ _ a i p⟩

theorem no_minimum (P : Type*) [Fintype P] [LinearOrder P] [Nonempty P] (blank : ∅ ∈ F) :
    IsLeast {n | Cover (opposite (service (P := P) (L := univ) (F := F))) n}
      ((F.erase ∅).card * Fintype.card P + 1) := by
  have e : (F.erase ∅).card * Fintype.card P = Fintype.card (Message F P) := by
    rw [Fintype.card_prod,Fintype.card_coe]
  rw [e]
  refine ⟨?_,fun _ h => no_lower blank h⟩
  obtain ⟨L,D,ok,_⟩ := negative (describes (P := P) (F := F) (L := univ))
  exact ⟨L,D,ok,False.elim⟩

end Mettapedia.Combinatorics.WitnessRigidity.BinaryCut
