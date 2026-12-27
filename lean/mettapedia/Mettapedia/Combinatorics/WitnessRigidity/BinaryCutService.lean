import Mettapedia.Combinatorics.WitnessRigidity.BinaryCutExact

/-!
# Arbitrary additional offers and the exact protocol for a shared budget
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BinaryCut
open Finset Matrix JointRank MenuSum
open scoped Classical

variable {I P : Type*} [Fintype I] [DecidableEq I] [Fintype P] [PartialOrder P]
  {F L : Finset (Finset I)}

/-- A request lists acceptable services and a common budget. The set of
offered services may have a larger domain family than the request. -/
def service (x : Offer P L) (z : ↥F × P) :=
  ∃ i ∈ x.2.val, i ∈ z.1.val ∧ x.1 i ≤ z.2

abbrev Message (F : Finset (Finset I)) (P : Type*) := ↥(F.erase ∅) × P

def code (z : ↥F × P) : Option (Message F P) :=
  if h : z.1.val = ∅ then none else some (⟨z.1.val,mem_erase.mpr ⟨h,z.1.property⟩⟩,z.2)

def run (m : Message F P) (x : Offer P L) :=
  ∃ i ∈ x.2.val, i ∈ m.1.val ∧ x.1 i ≤ m.2

omit [Fintype I] [Fintype P] in
theorem describes : Describes (service (P := P) (L := L) (F := F)) code run := by
  intro x z
  by_cases h : z.1.val = ∅
  · simp [service,code,h]
  simp [code,h,run,service]

theorem service_rank (K : Type*) [Field K] (down : Downward F) (sub : F ⊆ L) :
    (table K (service (P := P) (L := L) (F := F))).rank = Fintype.card (Message F P) := by
  refine le_antisymm (partition_rank K (positive describes)) ?_
  let incl : Offer P F → Offer P L := fun x => (x.1,⟨x.2.val,sub x.2.property⟩)
  have e : (table K (service (P := P) (L := L) (F := F))).submatrix incl id =
      table K (serve (P := P) (F := F)) := rfl
  have b := (table K (service (P := P) (L := L) (F := F))).rank_submatrix_le incl id
  rw [e,MenuSum.rank K P down] at b
  simpa only [Message,Fintype.card_prod,Fintype.card_coe] using b

theorem service_exact [Nonempty P] (down : Downward F) (sub : F ⊆ L)
    (live : (F.erase ∅).Nonempty) :
    let r := (F.erase ∅).card * Fintype.card P
    optimal (service (P := P) (L := L) (F := F)) r ∧
    IsLeast {d | Computes (service (P := P) (L := L) (F := F)) d} (Nat.clog 2 (r+1)+1) := by
  dsimp only
  have e : (F.erase ∅).card * Fintype.card P = Fintype.card (Message F P) := by
    rw [Fintype.card_prod,Fintype.card_coe]
  have pos : 0 < Fintype.card (Message F P) := e ▸
    Nat.mul_pos (card_pos.mpr live) Fintype.card_pos
  obtain ⟨s,hs⟩ := live
  have blank := down _ (mem_erase.mp hs).2 _ (empty_subset _)
  obtain ⟨a⟩ := ‹Nonempty P›
  let x : Offer P L := (fun _ => a,⟨∅,sub blank⟩)
  let y : ↥F × P := (⟨∅,blank⟩,a)
  have row : ∀ j : ↥F × P, ¬ service x j := by simp [service,x]
  have col : ∀ i : Offer P L, ¬ service i y := by simp [service,y]
  have rk := service_rank (P := P) ℚ down sub
  rw [e]
  exact ⟨separate describes rk x y row col,exact_depth describes rk pos x y row col⟩

end Mettapedia.Combinatorics.WitnessRigidity.BinaryCut
