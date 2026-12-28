import Mettapedia.Combinatorics.WitnessRigidity.GateBudgetFirst

/-!
# Transfer of excess binary cost through ordered restrictions
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.GateBudget
open Finset InversionBatches SharedNot
open scoped Classical

variable {X Y Z : Type*}

noncomputable section

/-- A function on a family of observations, with essential width. -/
structure Block (X : Type*) where
  raw : Pool X
  out : X → Bool
  width : ℕ
  needed : Essential raw out width
  varies : Varies out

/-- The extra cost over a binary tree with one leaf for each essential input. -/
def Hard (A : Block X) (k r : ℕ) :=
  ∀ ⦃i n⦄, i ≤ k → Cost A.raw A.out i n → A.width + r ≤ n + 1

structure Window (A : Block X) (B : Block Y) (e : Y → X) : Prop where
  same : A.out ∘ e = B.out
  inputs : pull e (start A.raw) ⊆ start B.raw
  count : (live e (start A.raw)).card ≤ B.width

variable {A : Block X} {B : Block Y} {C : Block Z} {k n r i j : ℕ}
variable {e : Y → X} {T U : Pool X} {p : X → Bool} {a b : ℕ}

theorem Window.varies (w : Window A B e) : Varies (A.out ∘ e) := w.same.symm ▸ B.varies

theorem Window.lower (w : Window A B e) (h : Hard B k r)
    (ht : Transfer e (start A.raw) T i n) (ho : A.out ∈ T) (hi : i ≤ k) :
    A.width + r ≤ n + 1 := by
  obtain ⟨u,v,hu,hv,he⟩ := ht.extract ho A.needed w.inputs w.count w.varies
  rw [w.same] at hv
  have hh := h (hu.trans hi) hv
  omega

theorem Window.raise (w : Window A B e) (h : Hard B k r) : Hard A k r := by
  rintro i n hi ⟨T,ht,ho⟩
  exact w.lower h (ht.transfer e) ho hi

theorem Window.test (w : Window A B e) (h : Hard B 0 r)
    (ht : Builds (start A.raw) U 0 a) (hp : p ∈ U)
    (g : Builds (insert (flip p) U) T i b) (ho : A.out ∈ T)
    (he : p ∘ e = B.out) : A.width + r ≤ a + b + 1 := by
  obtain ⟨v,hv,hh⟩ := ht.earlier hp (.inv hp g) ho (he.trans w.same.symm)
    A.needed w.inputs w.count w.varies
  rw [w.same] at hv
  have hc := h le_rfl hv
  omega

/-- Every accepting point of the test carries a hard restriction below
it. Every rejecting point carries a hard restriction above it. -/
def Flanked (A : Block X) (B : Block Y) (e : Y → X)
    (C : Block Z) {W : Type*} (D : Block W) :=
  ∀ y, (B.out y = true → ∃ l, Window A C l ∧ ∀ z, Seen A.raw (l z) (e y)) ∧
       (B.out y = false → ∃ u, Window A D u ∧ ∀ z, Seen A.raw (e y) (u z))

theorem Window.step {W : Type*} {D : Block W} (w : Window A B e) (h : Hard B 0 r)
    (hf : Flanked A B e C D) (hc : Hard C k r) (hd : Hard D k r) :
    Hard A (k+1) r := by
  intro i n hi ha
  cases i with
  | zero => exact w.raise h le_rfl ha
  | succ i =>
    obtain ⟨T,ht,ho⟩ := ha
    obtain ⟨U,p,a,b,hu,hp,g,rfl⟩ := ht.first
    by_cases he : p ∘ e = B.out
    · exact w.test h hu hp g ho he
    obtain ⟨y,hy⟩ := Function.ne_iff.mp he
    have hm : ∀ ⦃x y⦄, Seen A.raw x y → p x ≤ p y :=
      fun _ _ hxy => hu.preserves ((seen_start _).mpr hxy) p hp
    change p (e y) ≠ B.out y at hy
    cases hb : B.out y with
    | true =>
      obtain ⟨l,hl,hle⟩ := (hf y).1 hb
      have hp0 : p (e y) = false := Bool.eq_false_iff.mpr (hb ▸ hy)
      have hz (z) : p (l z) = false := le_antisymm ((hm (hle z)).trans_eq hp0) (by simp)
      apply hl.lower hc (hu.eliminate hp g ?_) ho (Nat.le_of_succ_le_succ hi)
      rintro ⟨x,y,hxy⟩
      exact hxy ((hz x).trans (hz y).symm)
    | false =>
      obtain ⟨u,hv,hle⟩ := (hf y).2 hb
      have hp1 : p (e y) = true := Bool.eq_true_of_not_eq_false (hb ▸ hy)
      have hz (z) : p (u z) = true := Bool.le_iff_imp.mp (hm (hle z)) hp1
      apply hv.lower hd (hu.eliminate hp g ?_) ho (Nat.le_of_succ_le_succ hi)
      rintro ⟨x,y,hxy⟩
      exact hxy ((hz x).trans (hz y).symm)

end

end Mettapedia.Combinatorics.WitnessRigidity.GateBudget
