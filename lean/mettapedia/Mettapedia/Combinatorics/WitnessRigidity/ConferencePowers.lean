import Mettapedia.Combinatorics.WitnessRigidity.TripleSignals
import Mettapedia.Combinatorics.WitnessRigidity.PackTests

/-!
# Sharp number of nonlinear equations for products of conference sections

On r independent copies, every defining system with free affine
equations and t equations of degree at most two satisfies 3r ≤ 2t.
Conversely this bound suffices. The input variables are the original
ten bits per block, with arbitrary cross terms allowed.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace ConferenceSection

open Observation

variable {J I : Type*} [Fintype J] [DecidableEq J] [Fintype I]

def copies (x : Finset (J × Site)) := ∀ j, table (Observation.row x j) ≠ 0

theorem copies_lower {A : Type*} (l : A → Finset (J × Site) → F)
    (q : I → Finset (J × Site) → F)
    (dl : ∀ i, LinearForm (l i)) (dq : ∀ i, DegreeLE (q i) 2)
    (system : ∀ x, copies x ↔ (∀ i, l i x = 0) ∧ ∀ i, q i x = 0) :
    3 * Fintype.card J ≤ 2 * Fintype.card I := by
  have b := equation_lower (V := fun _ : J => bits F (id : Finset Site → Finset Site))
    (P := fun _ => target) (b := fun _ => accepted 0)
    (p := fun _ => probe) (W := fun _ => bits F signal)
    (t := fun _ => origin F signal) (k := fun _ => 3)
    (fun _ => accepted_in 0) (fun _ => probe_hull) (fun _ => signal_cheap)
    (fun _ => origin_binary F signal) (fun _ => signal_hit) (fun _ => signal_lower)
    (fun i y => l i (flatten y)) (fun i y => q i (flatten y))
    (fun i => block_power.mpr (dl i).cost.degree) (fun i => block_power.mpr (dq i)) (by
      intro y
      simpa only [copies,row_flatten,All,target] using system (flatten y))
  simp only [sum_const_nat (fun _ _ => rfl),card_univ,F,ZMod.card] at b
  omega

/-- Count hits at one position in each half of the six labels. -/
def cross : ℕ := 0x8088d0e0a8d9e9dae2e3eb

theorem cross_good {x : Finset Site} (h : table x ≠ 0) : equation cross x = 0 := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp (show x ∈ support by simpa [table] using h)
  rw [equation,accepted,slot_point]
  revert i
  decide +kernel

theorem cross_bad : equation cross (rejected 0) = 1 ∧ equation cross (rejected 19) = 1 := by
  simp only [equation,rejected,slot_point]
  decide +kernel

theorem cross_binary {x : Finset Site} (a : diagonal x) (b : equation left x = 0) :
    equation cross x = 0 ∨ equation cross x = 1 := by
  rcases (best_single x).mp ⟨a,b⟩ with h|rfl|rfl
  · exact Or.inl (cross_good h)
  · exact Or.inr cross_bad.1
  exact Or.inr cross_bad.2

theorem left_cross (x : Finset Site) :
    table x ≠ 0 ↔ diagonal x ∧ equation left x = 0 ∧ equation cross x = 0 := by
  refine ⟨fun h => ⟨(equations_good h).1,(equations_good h).2.1,cross_good h⟩,?_⟩
  rintro ⟨a,b,c⟩
  rcases (best_single x).mp ⟨a,b⟩ with h|rfl|rfl
  · exact h
  · exact (one_ne_zero (cross_bad.1.symm.trans c)).elim
  exact (one_ne_zero (cross_bad.2.symm.trans c)).elim

def tie (i : J × Fin 5) (x : Finset (J × Site)) :=
  bit F (i.1,true,i.2) x - bit F (i.1,false,i.2) x

omit [Fintype J] in
theorem tie_linear (i : J × Fin 5) : LinearForm (tie i) :=
  (LinearForm.bit _ _).sub (LinearForm.bit _ _)

omit [Fintype J] in
theorem tied (x : Finset (J × Site)) :
    (∀ i, tie i x = 0) ↔ ∀ j, diagonal (Observation.row x j) := by
  simp only [tie,Prod.forall,diagonal,bit_row]

theorem copies_exact :
    (∃ q : I → Finset (J × Site) → F, (∀ i, DegreeLE (q i) 2) ∧
      ∀ x, copies x ↔ (∀ i, tie i x = 0) ∧ ∀ i, q i x = 0) ↔
      3 * Fintype.card J ≤ 2 * Fintype.card I := by
  refine ⟨fun ⟨q,h,e⟩ => copies_lower tie q tie_linear h e,?_⟩
  intro size
  let R := Fintype.card J
  let L (c : ℕ) (j : J) (x : Finset (J × Site)) := equation c (Observation.row x j)
  let V := bits F (id : Finset (J × Site) → Finset (J × Site))
  have cost (c j) : L c j ∈ power V 2 := power_id.mpr (row_degree j (equation_degree c))
  let D := fun x => (∀ i, tie i x = 0) ∧ ∀ j, L left j x = 0
  have cap : R ≤ Fintype.card (Fin ((R+1)/2)) * (3-1) := by rw [Fintype.card_fin]; omega
  obtain ⟨g,hg,eg⟩ := pack_boolean (K := F) (D := D) 3 (by decide)
    (I := Fin ((R+1)/2)) (J := J) cap (L cross) (cost cross)
    (fun x hx j => cross_binary ((tied x).mp hx.1 j) (hx.2 j))
  have slots : R + Fintype.card (Fin ((R+1)/2)) ≤ Fintype.card I := by
    rw [Fintype.card_fin]
    unfold R
    omega
  obtain ⟨t,ht,et⟩ := join_tests (A := J) (B := Fin ((R+1)/2)) slots (L left) g
    (cost left) hg
  refine ⟨t,fun i => power_id.mp (ht i),?_⟩
  intro x
  rw [et]
  have ok : copies x ↔ D x ∧ ∀ j, L cross j x = 0 := by
    simp only [D,tied,L,copies,left_cross,forall_and]
    exact and_assoc.symm
  rw [ok]
  constructor
  · exact fun ⟨d,h⟩ => ⟨d.1,d.2,(eg x d).mpr h⟩
  rintro ⟨a,b,c⟩
  exact ⟨⟨a,b⟩,(eg x ⟨a,b⟩).mp c⟩

end ConferenceSection

end Mettapedia.Combinatorics.WitnessRigidity
