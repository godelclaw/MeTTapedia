import Mettapedia.Combinatorics.WitnessRigidity.PaletteSimplex

/-!
# Counting occurrences outside four vertices
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Palette

open Lift

abbrev Three (Y : Type*) := Y × Y × Y

def extras {Y : Type*} (e : Three Y) : List Y := [e.1,e.2.1,e.2.2]
def recordRow {Y : Type*} (e : Three Y) (r : Y → F) : Triple :=
  (r e.1,r e.2.1,r e.2.2)

variable {Y : Type*} [AddCommGroup Y] {A : Set Y} {e : Three Y}

def Covers (S : Simplex A 4) (e : Three Y) : Prop :=
  ∀ x ∈ A, (∃ i, S.x i = x) ∨ x ∈ extras e

theorem cover_extra (f : A.Finite) (n : A.ncard ≤ 7) (S : Simplex A 4) :
    ∃ e, Covers S e := by
  let T := A \ Set.range S.x
  have t : T.ncard ≤ 3 := by have := S.free f; unfold T; omega
  suffices g : ∃ e : Three Y, ∀ x ∈ T, x ∈ extras e by
    obtain ⟨e,h⟩ := g
    exact ⟨e,fun x k => or_iff_not_imp_left.mpr fun r => h x ⟨k,r⟩⟩
  have k : T.Finite := f.sdiff
  match u : T.ncard with
  | 0 =>
    rw [(Set.ncard_eq_zero k).mp u]
    exact ⟨(0,0,0),by simp⟩
  | 1 =>
    obtain ⟨x,h⟩ := Set.ncard_eq_one.mp u
    exact ⟨(x,x,x),by simp [h,extras]⟩
  | 2 =>
    obtain ⟨x,y,_,h⟩ := Set.ncard_eq_two.mp u
    exact ⟨(x,y,y),by simp [h,extras]⟩
  | 3 =>
    obtain ⟨x,y,z,_,_,_,h⟩ := Set.ncard_eq_three.mp u
    exact ⟨(x,y,z),by simp [h,extras]⟩
  | k+4 => omega

omit [AddCommGroup Y] in
theorem repeated {x y : Y} (r : Y → F) (L : List Y) {c : F}
    (hx : x ∈ L) (hy : y ∈ L) (ne : x ≠ y) (a : r x = c) (b : r y = c) :
    2 ≤ (L.map r).count c := by
  induction L with
  | nil => simp at hx
  | cons z L ih =>
    rw [List.map_cons,List.count_cons]
    by_cases g : x = z
    · subst z
      have t : 0 < (L.map r).count c := List.count_pos_iff.mpr (List.mem_map.mpr
        ⟨y,(List.mem_cons.mp hy).resolve_left (Ne.symm ne),b⟩)
      rw [a,beq_self_eq_true]
      exact Nat.succ_le_succ t
    by_cases h : y = z
    · subst z
      have t : 0 < (L.map r).count c := List.count_pos_iff.mpr (List.mem_map.mpr
        ⟨x,(List.mem_cons.mp hx).resolve_left ne,a⟩)
      rw [b,beq_self_eq_true]
      exact Nat.succ_le_succ t
    exact le_trans (ih ((List.mem_cons.mp hx).resolve_left g)
      ((List.mem_cons.mp hy).resolve_left h)) (Nat.le_add_right ..)

omit [AddCommGroup Y] in
theorem extra_val {r : Y → F} {x : Y} (h : x ∈ extras e) :
    r x ∈ samples (recordRow e r) :=
  List.mem_map.mpr ⟨x,h,rfl⟩

omit [AddCommGroup Y] in
theorem record_seen {r : Y → F} {x : Y} (h : x ∈ extras e) (l : r x = -1) :
    seen (recordRow e r) := by
  have d := extra_val (r := r) h
  rw [l] at d
  simpa [samples,seen,eq_comm] using d

end Palette
end Mettapedia.Combinatorics.WitnessRigidity
