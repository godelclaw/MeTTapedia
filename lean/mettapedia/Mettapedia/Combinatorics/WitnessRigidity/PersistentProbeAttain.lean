import Mettapedia.Combinatorics.WitnessRigidity.PersistentProbeBlocks

/-!
# A matching lower bound for raising the coverage by one
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PersistentProbe
open Finset
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}

variable {H G W : Finset (Finset I)} {C : Finset I → Finset I} {D N : ℕ}

variable {l : ℕ}

def forcing (a k l : ℕ) : Finset (Finset (Site a k l)) :=
  univ.filter fun E => E.card = a+2 ∧ ∀ i : Fin k, a+1 ≤ (E ∩ block i).card

theorem mem_forcing {E : Finset (Site a k l)} :
    E ∈ forcing a k l ↔ E.card = a+2 ∧ ∀ i : Fin k, a+1 ≤ (E ∩ block i).card := by
  simp [forcing]

theorem forcing_pair {x y : Site a k l} (hx : x ∉ extra a k l) (hy : y ∉ extra a k l)
    (hne : x ≠ y) (hc : ∀ i : Fin k, x ∈ block i ∨ y ∈ block i) :
    insert x (insert y (extra a k l)) ∈ forcing a k l := by
  rw [mem_forcing,card_insert_of_notMem (by simp [hne,hx]),card_insert_of_notMem hy,extra_card]
  refine ⟨rfl,fun i => ?_⟩
  have hs : extra a k l ⊆ insert x (insert y (extra a k l)) := by intro; simp; tauto
  have hl := subset_inter hs (extra_subset i)
  conv_lhs => rw [← extra_card a k l]
  apply card_lt_card
  rw [ssubset_iff_of_subset hl]
  rcases hc i with hh|hh
  · exact ⟨x,mem_inter.mpr ⟨by simp,hh⟩,hx⟩
  exact ⟨y,mem_inter.mpr ⟨by simp,hh⟩,hy⟩

theorem forcing_all (hk : 2 ≤ k) :
    vertices (forcing a k l) = univ := by
  let _ : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.mpr hk
  have pair (i j : Fin k) (h : i ≠ j) :
      insert (center i) (insert (center j) (extra a k l)) ∈ forcing a k l := by
    refine forcing_pair (by simp [extra,center]) (by simp [extra,center])
      (by simp [center,h]) fun e => ?_
    rw [block_center,block_center]
    grind
  apply eq_univ_of_forall
  intro x
  rw [mem_vertices]
  rcases x with x|i|⟨i,j⟩
  · obtain ⟨i,j,hij⟩ := exists_pair_ne (Fin k)
    exact ⟨_,pair i j hij,by simp [extra]⟩
  · obtain ⟨j,hj⟩ := exists_ne i
    exact ⟨_,pair i j hj.symm,mem_insert_self _ _⟩
  refine ⟨insert (center i) (insert (leaf i j) (extra a k l)),?_,by simp [leaf]⟩
  exact forcing_pair (by simp [extra,center]) (by simp [extra,leaf])
    (by simp [center,leaf]) (fun e => by rw [block_center,block_leaf]; tauto)

theorem Hits.contains (hr : Hits H k R) (hu : ∀ E ∈ H, E.card = k) :
    vertices H ⊆ R := by
  intro i hi
  obtain ⟨E,he,hx⟩ := mem_vertices.mp hi
  have heq : E ∩ R = E := eq_of_subset_of_card_le inter_subset_left
    ((hu _ he).le.trans (hr _ he))
  exact (mem_inter.mp (show i ∈ E ∩ R from heq.symm ▸ hx)).2

theorem forcing_size (hk : 2 ≤ k) {R : Finset (Site a k l)}
    (hr : Hits (forcing a k l) (a+2) R) : R.card = a + k*(l+1) := by
  have hs := hr.contains fun _ he => (mem_forcing.mp he).1
  rw [forcing_all hk] at hs
  rw [Subset.antisymm (subset_univ R) hs]
  simp [Site]
  ring

theorem hits_of_inter [u : DecidableEq I] (hp : ∀ E ∈ H, k ≤ (E ∩ R).card) :
    Hits H k R := by
  intro E he
  have hi := hp E he
  have hs : u = (fun i j => Classical.propDecidable (i = j)) := Subsingleton.elim _ _
  rw [hs] at hi
  exact hi

theorem upgrade_attained (a D : ℕ) (hd : 1 ≤ D) :
    ∃ (I : Type) (S : Finset I) (W H : Finset (Finset I)), W.Nonempty ∧
      (common S W).card = a ∧ (∀ Z ∈ W, Z ⊆ S ∧ Hits H (a+1) Z ∧ Z.card ≤ D+a) ∧
      (∀ R, Hits H (a+2) R → R.card = (D+2)^2/4 + a) ∧ Hits H (a+2) S := by
  let k := pivot 1 (D+2)
  let l := D+1-k
  have hk : 2 ≤ k := double_le_pivot (t := 1) (by omega)
  have hl : k ≤ D+1 := by simp only [k,pivot,one_mul]; omega
  let _ : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp (by omega)
  refine ⟨Site a k l,univ,blocks a k l,forcing a k l,by simp [blocks],
    by rw [blocks_common hk,extra_card],?_,?_,?_⟩
  · intro Z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact ⟨subset_univ _,hits_of_inter (fun _ he => (mem_forcing.mp he).2 i),
      (block_size i).trans (by unfold l; omega)⟩
  · intro R hr
    rw [forcing_size hk hr,← peak_one,peak,gain,Nat.choose_one_right,add_comm]
    exact congrArg (· + a) (congrArg (k * ·) (show l+1 = D+2-k by unfold l; omega))
  apply hits_of_inter
  intro E he
  rw [inter_univ,(mem_forcing.mp he).1]

end

end Mettapedia.Combinatorics.WitnessRigidity.PersistentProbe
