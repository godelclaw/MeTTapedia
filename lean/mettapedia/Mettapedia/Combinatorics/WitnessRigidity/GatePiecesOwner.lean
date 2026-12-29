import Mettapedia.Combinatorics.WitnessRigidity.GatePiecesList

/-!
# Variable partitions recovered from a record of gate pairs
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.GatePieces
open Finset DynamicCover
open scoped Classical

noncomputable section

variable {I H : Type*} {k s b : ℕ} {D : DAG I H k} {x : I → Bool}
variable {g h t : H} {L R : List (H × H)} {i : I}

/-- Every variable belongs to the region that reads it, or to a
singleton if it is skipped. Large regions on malformed records contribute
no reads, so the partition is defined on all records. -/
def addRegion (s : ℕ) (U : Finset I) (f : I → Finset I) (i : I) :=
  if i ∈ U ∧ U.card ≤ 2*s then U else f i

def mark (D : DAG I H k) (s : ℕ) : List (H × H) → I → Finset I
  | [] => fun i => {i}
  | (_,q) :: L => addRegion s (region D q L) (mark D s L)

def owner (D : DAG I H k) (s : ℕ) (g : H) (L : List (H × H)) :=
  addRegion s (region D g L) (mark D s L)

theorem mark_small (D : DAG I H k) (s : ℕ) (L : List (H × H)) (i : I) :
    i ∈ mark D s L i ∧ (mark D s L i).card ≤ max 1 (2*s) := by
  induction L with
  | nil => simp [mark]
  | cons p L ih =>
    obtain ⟨p,q⟩ := p
    rw [mark,addRegion]
    split
    · next h => exact ⟨h.1,h.2.trans (le_max_right _ _)⟩
    exact ih

theorem owner_small (D : DAG I H k) (s : ℕ) (g : H) (L : List (H × H)) (i : I) :
    i ∈ owner D s g L i ∧ (owner D s g L i).card ≤ max 1 (2*s) := by
  rw [owner,addRegion]
  split
  · next h => exact ⟨h.1,h.2.trans (le_max_right _ _)⟩
  exact mark_small D s L i

theorem ready_mix {z : I → Bool} (y : Finset I → I → Bool)
    (hy : ∀ U, Steps D s (y U) L)
    (he : ∀ i ∈ foot D L, y (mark D s L i) i = z i) : Ready D L z := by
  induction L with
  | nil => simp [Ready]
  | cons p L ih =>
    obtain ⟨p,q⟩ := p
    simp only [Steps] at hy
    have hr : Ready D L z := by
      apply ih (fun U => (hy U).2.2.2)
      intro i hi
      have hh := he i (by rw [foot]; exact mem_union_right _ hi)
      rwa [mark,addRegion,ite_eq_right (fun h => (mem_sdiff.mp h.1).2 hi)] at hh
    have hu := hy (region D q L)
    have hp : D.yes p z := by
      refine hu.2.2.1 z ?_ hr
      intro i hi
      have hh := he i (by rw [foot]; exact mem_union_left _ (hu.1 (region_sub hi)))
      rwa [mark,addRegion,ite_eq_left ⟨hi,hu.2.1⟩] at hh
    intro u h
    rcases List.mem_cons.mp h with rfl | h
    · exact hp
    exact hr _ h

theorem mix (y : Finset I → I → Bool) (hy : ∀ U, Partial D s g (y U) L) :
    D.yes g (fun i => y (owner D s g L i) i) := by
  have hh := hy (region D g L)
  apply hh.last
  · intro i hi
    rw [owner,addRegion,ite_eq_left ⟨hi,hh.left.trans (by omega)⟩]
  · apply ready_mix y (fun U => (hy U).steps)
    intro i hi
    rw [owner,addRegion,ite_eq_right (fun h => (mem_sdiff.mp h.1).2 hi)]

theorem Partial.accept (h : Partial D s g x L) : D.yes g x :=
  mix (fun _ => x) (fun _ => h)

end

end Mettapedia.Combinatorics.WitnessRigidity.GatePieces
