import Mettapedia.Combinatorics.WitnessRigidity.IsolationEquations

/-!
# Coordinate restrictions and the true literals of changing clauses
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Isolation
open Finset CrossRead
open scoped Classical

noncomputable section

variable {Y : Type*} [Fintype Y] {c : ℕ}

abbrev Literal (Y : Type*) := Y × Bool
abbrev Clause (Y : Type*) := Finset (Literal Y)
abbrev CNF (Y : Type*) := Finset (Clause Y)

def holds (y : Bits Y) (l : Literal Y) := y l.1 = l.2

def model (A : CNF Y) (y : Bits Y) :=
  ∀ C ∈ A, ∃ l ∈ C, holds y l

abbrev Window (Y : Type*) (c : ℕ) := Fin c → Option (Literal Y)

def inside (u : Window Y c) : Finset (Bits Y) :=
  univ.filter (fun y => ∀ i l, u i = some l → holds y l)

@[simp] theorem mem_inside {u : Window Y c} {y : Bits Y} :
    y ∈ inside u ↔ ∀ i l, u i = some l → holds y l := by simp [inside]

theorem card_window (Y : Type*) [Fintype Y] (c : ℕ) :
    Fintype.card (Window Y c) = (2 * Fintype.card Y + 1)^c := by
  simp [Window,Literal,mul_comm]

theorem affine_inside (u : Window Y c) : Affine (inside u) := by
  let S (i : Fin c) : Finset (Bits Y) := match u i with
    | none => univ
    | some l => cylinder l.1 l.2
  have ha (i : Fin c) : Affine (S i) := by
    unfold S
    split
    · exact affine_top
    · exact affine_cylinder _ _
  let G (s : Finset (Fin c)) := univ.filter (fun y => ∀ i ∈ s, y ∈ S i)
  have hg (s : Finset (Fin c)) : Affine (G s) := by
    induction s using Finset.induction_on with
    | empty => simpa [G] using (affine_top (Y := Y))
    | @insert i s _ ih =>
      have : G (insert i s) = S i ∩ G s := by ext; simp [G]
      exact this.symm ▸ (ha i).inter ih
  have : inside u = G univ := by
    ext y
    simp only [mem_inside,G,mem_filter,mem_univ,true_and,forall_true_left]
    apply forall_congr'
    intro i
    unfold S holds
    cases u i <;> simp
  rw [this]
  exact hg _

/-- At one model, protect each extra clause by a single true literal.
The width and number of the shared clauses are unrestricted. -/
theorem protect {A B : CNF Y} {y : Bits Y} (hy : model A y)
    (h : (A \ B).card ≤ c) :
    ∃ u : Window Y c, y ∈ inside u ∧ ∀ z ∈ inside u, model B z → model A z := by
  let C := A \ B
  have hc : Fintype.card C ≤ Fintype.card (Fin c) := by rw [Fintype.card_coe,Fintype.card_fin]; exact h
  let e := (Function.Embedding.nonempty_of_card_le hc).some
  have hl (a : C) : ∃ l ∈ a.val, holds y l := hy _ (mem_sdiff.mp a.property).1
  choose L hin ht using hl
  let u := Function.extend e (fun a => some (L a)) (fun _ => none)
  have he (a : C) : u (e a) = some (L a) := e.injective.extend_apply _ _ _
  refine ⟨u,mem_inside.mpr ?_,?_⟩
  · intro i l hi
    by_cases h' : ∃ a, e a = i
    · obtain ⟨a,rfl⟩ := h'
      rw [he] at hi
      exact Option.some.inj hi ▸ ht a
    · simp [u,h'] at hi
  · intro z hz hb D hd
    by_cases h' : D ∈ B
    · exact hb _ h'
    · let a : C := ⟨D,mem_sdiff.mpr ⟨hd,h'⟩⟩
      exact ⟨L a,hin a,mem_inside.mp hz _ _ (he a)⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.Isolation
