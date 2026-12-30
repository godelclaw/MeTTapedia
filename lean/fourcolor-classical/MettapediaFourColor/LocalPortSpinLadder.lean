import MettapediaFourColor.LocalPortSpinWindow

/-!
# Two-ring bands above a fixed base
-/
namespace FourColor.Augment.Local.Port.Vertex.Spin
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
open Cube Loom

abbrev Base := Fin 91
abbrev Cellar := Fin 30
abbrev Seam := Fin 15
abbrev Band := Fin 45
abbrev Point (n : ℕ) := Option (Base ⊕ Fin n × Cellar)

variable {n : ℕ}

def foot (x : Base) : Point n := some (.inl x)
def tile (j : Fin n) (x : Cellar) : Point n := some (.inr (j,x))
def pole : Point n := none

def baseEnd (x : Seam) : Base := ⟨76 + x.val,by omega⟩
def cellEnd (x : Seam) : Cellar := ⟨15 + x.val,by omega⟩
def seam (k : Fin (n + 1)) (x : Seam) : Point n :=
  Fin.cases (foot (baseEnd x)) (fun j => tile j (cellEnd x)) k

def start (x : Seam) : Band := ⟨x.val,by omega⟩
def later (x : Cellar) : Band := ⟨15 + x.val,by omega⟩
def mount {A : Type} (u : Seam → A) (v : Cellar → A) (x : Band) : A :=
  if h : x.val < 15 then u ⟨x.val,h⟩ else v ⟨x.val - 15,by omega⟩
def window (j : Fin n) : Band → Point n := mount (seam j.castSucc) (tile j)

theorem at_start (j : Fin n) (x : Seam) : window j (start x) = seam j.castSucc x := by
  simp [window,mount,start,x.isLt]
theorem at_later (j : Fin n) (x : Cellar) : window j (later x) = tile j x := by
  simp [window,mount,later]
theorem split_band (x : Band) : (∃ i, x = start i) ∨ ∃ i, x = later i := by
  by_cases h : x.val < 15
  · exact .inl ⟨⟨x.val,h⟩,rfl⟩
  · exact .inr ⟨⟨x.val - 15,by omega⟩,Fin.ext (by simp [later]; omega)⟩

theorem seam_zero (x : Seam) : seam (0 : Fin (n + 1)) x = foot (baseEnd x) := rfl
theorem seam_next (j : Fin n) (x : Seam) : seam j.succ x = tile j (cellEnd x) := by
  simp [seam]

def field (u : Base → Ink) (v : Cellar → Ink) (a : Ink) : Point n → Ink
  | none => a
  | some (.inl x) => u x
  | some (.inr (_,x)) => v x

def Linked (u : Base → Ink) (v : Cellar → Ink) :=
  ∀ x, u (baseEnd x) = v (cellEnd x)

variable {u : Base → Ink} {v : Cellar → Ink} {a : Ink}

theorem Linked.see (h : Linked u v) (k : Fin (n + 1)) (x : Seam) :
    field u v a (seam k x) = u (baseEnd x) := by
  induction k using Fin.cases with
  | zero => rfl
  | succ j => rw [seam_next]; exact (h x).symm

theorem Linked.span (h : Linked u v) (j : Fin n) :
    field u v a ∘ window j = mount (u ∘ baseEnd) v := by
  funext x
  rcases split_band x with ⟨i,rfl⟩|⟨i,rfl⟩
  · rw [Function.comp_apply,at_start,h.see]
    simp [mount,start,i.isLt]
  · rw [Function.comp_apply,at_later]
    simp [mount,later,tile,field]

theorem size (n : ℕ) : Fintype.card (Point n) = 92 + n * 30 := by
  simp [Point,Base,Cellar,Fintype.card_option]
  omega

end
end FourColor.Augment.Local.Port.Vertex.Spin
