import MettapediaFourColor.GraphRotationRows
import MettapediaFourColor.TriangularRotationSphere
import MettapediaFourColor.LocalPortFreezeArray

/-!
# Checking cyclic stars by their consecutive pairs
-/
namespace FourColor.Augment.Local.Port.Vertex.Freeze
open SimpleGraph Relation Equiv Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {W : Type}

/-- From x through the displayed intermediate sites to y. -/
def Along (P : W → W → Prop) (x : W) (l : List W) (y : W) : Prop :=
  match l with
  | [] => P x y
  | b::t => P x b ∧ Along P b t y

theorem along_iff (P : W → W → Prop) (x : W) (l : List W) (y : W) :
    Along P x l y ↔
      ∀ i (e : i < (x :: l).length), P (x :: l)[i]
        ((l ++ [y])[i]'(by simpa using e)) := by
  induction l generalizing x with
  | nil =>
    simp [Along]
  | cons a l ih =>
    rw [Along, ih]
    constructor
    · rintro ⟨h,f⟩ (_|i) e
      · exact h
      · simpa only [List.cons_append,List.getElem_cons_succ] using
          f i (by simpa using e)
    intro h
    exact ⟨h 0 (by simp),fun i e => by
      have a1 := h i.succ (by simpa using e)
      rw [List.getElem_cons_succ] at a1
      simpa only [List.cons_append,List.getElem_cons_succ] using a1⟩

theorem along_split (P : W → W → Prop) (x : W) (l : List W) (y : W) (t : List W) (z : W) :
    Along P x (l ++ y :: t) z ↔ Along P x l y ∧ Along P y t z := by
  induction l generalizing x with
  | nil => simp [Along]
  | cons _ _ ih => simp only [List.cons_append,Along,ih,and_assoc]

variable [DecidableEq W] {x y u : W} {l : List W}

theorem close_next (h : (x :: l).Nodup) (i : ℕ) (e : i < (x :: l).length) :
    (x :: l).formPerm (x :: l)[i] = (l ++ [x])[i]'(by simpa using e) := by
  by_cases a : i < l.length
  · rw [List.formPerm_apply_lt_getElem _ h i (by simpa using a),
      List.getElem_cons_succ,List.getElem_append_left a]
  have z : i = l.length := by simp at e; omega
  subst i
  rw [List.formPerm_apply_getElem_length]
  simp

theorem closing (P : W → W → Prop) (h : (x :: l).Nodup) :
    Along P x l x ↔ ∀ y ∈ x :: l, P y ((x :: l).formPerm y) := by
  rw [along_iff]
  constructor
  · intro f y hy
    obtain ⟨i,e,rfl⟩ := List.getElem_of_mem hy
    rw [close_next h i e]
    exact f i e
  intro f i e
  rw [← close_next h i e]
  exact f _ (List.getElem_mem _)

def Corner (L : W → List W) (u x y : W) := x ∈ L u ∧ (L u).formPerm x = y

def Trio (L : W → List W) (u x y : W) :=
  Corner L u x y ∧ Corner L x y u ∧ Corner L y u x

theorem Trio.cycle {L : W → List W} (h : Trio L u x y) : Trio L x y u :=
  ⟨h.2.1,h.2.2,h.1⟩

theorem walk_star {L : W → List W} (nd : (L u).Nodup) (e : L u = x :: l) :
    Along (Corner L u) x l x := by
  rw [e] at nd
  exact (closing _ nd).mpr (by intro y hy; unfold Corner; rw [e]; exact ⟨hy,rfl⟩)

structure Atlas (L : W → List W) : Prop where
  simple : ∀ i, i ∉ L i
  separate : ∀ i, (L i).Nodup
  faces : ∀ i j k, Corner L i j k → Trio L i j k

namespace Atlas

variable {L : W → List W} (a : Atlas L)

include a in
theorem reverse (h : x ∈ L u) : u ∈ L x := by
  have t := (a.faces u x _ ⟨h,rfl⟩).2.1
  exact t.2 ▸ List.formPerm_apply_mem_of_mem t.1

def graph (a : Atlas L) : SimpleGraph W where
  Adj u v := v ∈ L u
  symm := ⟨fun _ _ h => a.reverse h⟩
  loopless := ⟨a.simple⟩

def book (a : Atlas L) : GraphRotationRows.Rows a.graph :=
  ⟨L, a.separate, fun _ _ => Iff.rfl⟩

open SimpleGraphDartRotation ExceptionalOverlap

theorem triangular [a.graph.LocallyFinite] (outer : a.graph.Dart) :
    Triangular (a.book.rotation outer) := by
  intro d
  let i := d.fst
  let j := d.snd
  let k := (L j).formPerm i
  have tri : Trio L j i k := a.faces _ _ _ ⟨d.adj.symm,rfl⟩
  apply SimpleGraph.Dart.ext
  change ((L k).formPerm j, (L ((L k).formPerm j)).formPerm k) = (i,j)
  rw [tri.2.2.2,tri.2.1.2]

end Atlas

end
end FourColor.Augment.Local.Port.Vertex.Freeze
