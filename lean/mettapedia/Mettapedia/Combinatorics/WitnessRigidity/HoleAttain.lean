import Mettapedia.Combinatorics.WitnessRigidity.HoleShared

/-!
# The sharp cost of a shared detector at odd length
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Hole
open scoped Classical
open Finset Module Locus
variable {I : Type*} [Fintype I] [DecidableEq I]

variable {S : Finset (Cube I)} {r : ℕ}

theorem shared_of_missing (m : Fintype.card I = 2*r+1) {T : Finset I}
    (odd : Odd #T) (miss : ∀ x ∈ S, swap T x ∉ S) : Shared S r := by
  obtain ⟨L,ok⟩ := odd_mask m T odd
  refine ⟨L,fun x a y b z => ?_⟩
  rcases (ok _ (mask_binary _)).mp z with e|e
  · exact mask_eq (x := x) (by rw [e]; simp [changes,mask,funext_iff])
  have eq : y = swap T x := mask_eq (x := x) (by rw [swap_changes,e])
  exact False.elim (miss x a (eq ▸ b))

theorem shared_sharp (m : Fintype.card I = 2*r+1) (pos : 0 < r) :
    (∃ S : Finset (Cube I), Shared S r ∧ 2 * #S = 2 ^ Fintype.card I) ∧
    ∀ S : Finset (Cube I), Shared S r → 2 * #S ≤ 2 ^ Fintype.card I := by
  refine ⟨?_,fun _ a => a.half (by omega) (by omega)⟩
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card I)
  let S := univ.filter (fun x : Cube I => x i = false)
  let e := swap {i}
  have eq (x : Cube I) : e x ∈ S ↔ x ∉ S := by simp [S,e,swap]
  have miss (x) (a : x ∈ S) : e x ∉ S := fun u => (eq x).mp u a
  refine ⟨S,shared_of_missing m (T := {i}) (by simp) miss,?_⟩
  have b : S.map e.toEmbedding = Sᶜ := by
    ext x
    constructor
    · intro a
      obtain ⟨y,t,rfl⟩ := mem_map.mp a
      exact mem_compl.mpr (miss _ t)
    intro a
    refine mem_map.mpr ⟨e.symm x,?_,e.apply_symm_apply x⟩
    by_contra v
    exact mem_compl.mp a (by simpa using (eq _).mpr v)
  have f := card_le_univ S
  have q := congrArg Finset.card b
  rw [card_map,card_compl] at q
  rw [show 2 ^ Fintype.card I = Fintype.card (Cube I) by simp [Cube]]
  omega

end Mettapedia.Combinatorics.WitnessRigidity.Hole
