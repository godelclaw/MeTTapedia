import Mettapedia.Combinatorics.WitnessRigidity.DynamicCoverSplice
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Fintype.Pi

/-!
# Flattenings of finite relations

Each row and column specifies a full word. Only the selected row
coordinates and the complementary column coordinates are read. This
convention makes permutation invariance transparent. The projection
lemma removes both the duplicated words and the zero rows and columns.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ColourCut
open Matrix
open scoped Classical

variable {V C I J K : Type*}

def join (s : V → Bool) (x y : V → C) : V → C :=
  fun i => if s i then x i else y i

noncomputable def flat (K : Type*) [Field K] (P : (V → C) → Prop) (s : V → Bool) :
    Matrix (V → C) (V → C) K :=
  of fun x y => if P (join s x y) then 1 else 0

def Covers (P : (V → C) → Prop) (s : V → Bool) (r : I → V → C) :=
  ∀ x, P x → ∃ i, ∀ v, s v = true → r i v = x v

variable [Field K] {P : (V → C) → Prop} {s : V → Bool}

theorem flat_ne (x y : V → C) : flat K P s x y ≠ 0 ↔ P (join s x y) := by
  simp [flat]

theorem flip (K : Type*) [Field K] (P : (V → C) → Prop) (s : V → Bool) :
    flat K P (!s ·) = (flat K P s)ᵀ := by
  ext x y
  have e : join (!s ·) x y = join s y x := by
    funext v
    cases t : s v <;> simp [join, t]
  simp [flat, e]

theorem sample_rows {A B : Type*} [Finite A] [Fintype B] [Finite I]
    (M : Matrix A B K) (r : I → A)
    (h : ∀ a b, M a b ≠ 0 → ∃ i, M.row (r i) = M.row a) :
    (M.submatrix r id).rank = M.rank := by
  refine le_antisymm (rank_submatrix_le M r id) ?_
  rw [rank_eq_finrank_span_row, rank_eq_finrank_span_row]
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨a, rfl⟩
  by_cases nz : ∃ b, M a b ≠ 0
  · obtain ⟨b, hb⟩ := nz
    obtain ⟨i, e⟩ := h a b hb
    exact Submodule.subset_span ⟨i, e⟩
  · have z : M.row a = 0 := funext fun b => by
      exact Classical.byContradiction fun t => nz ⟨b, t⟩
    rw [z]
    exact zero_mem _

theorem Covers.agree {r : I → V → C} (h : Covers P s r)
    {x y : V → C} (nz : flat K P s x y ≠ 0) :
    ∃ i, ∀ b, flat K P s (r i) b = flat K P s x b := by
  obtain ⟨i, hi⟩ := h _ ((flat_ne _ _).mp nz)
  refine ⟨i, fun b => ?_⟩
  have e : join s (r i) b = join s x b := by
    funext v
    cases t : s v with
    | true => simpa [join, t] using hi v t
    | false => simp [join, t]
  simp [flat, e]

variable [Fintype V] [Fintype C] [DecidableEq V] [Fintype I] [Fintype J]

theorem Covers.bound {r : I → V → C} (h : Covers P s r) (K : Type*) [Field K] :
    (flat K P s).rank ≤ Fintype.card I := by
  rw [← sample_rows (flat K P s) r]
  · exact rank_le_card_height _
  intro x y nz
  obtain ⟨i, e⟩ := h.agree nz
  exact ⟨i, funext e⟩

theorem projection {r : I → V → C} {c : J → V → C}
    (h : Covers P s r) (g : Covers P (!s ·) c) (K : Type*) [Field K] :
    ((flat K P s).submatrix r c).rank = (flat K P s).rank := by
  have left : ((flat K P s).submatrix r id).rank = (flat K P s).rank := by
    apply sample_rows
    intro x y nz
    obtain ⟨i, e⟩ := h.agree nz
    exact ⟨i, funext e⟩
  rw [← left, ← rank_transpose, ← rank_transpose ((flat K P s).submatrix r id)]
  apply sample_rows ((flat K P s).submatrix r id)ᵀ c
  intro y i nz
  have hn : flat K P (!s ·) y (r i) ≠ 0 := by rw [flip]; exact nz
  obtain ⟨j, e⟩ := g.agree hn
  rw [flip] at e
  exact ⟨j, funext fun a => e (r a)⟩

theorem rename (K : Type*) [Field K] (p : V ≃ V)
    (h : ∀ x, P (x ∘ p) ↔ P x) (s : V → Bool) :
    (flat K P (s ∘ p)).rank = (flat K P s).rank := by
  let e : (V → C) ≃ (V → C) := Equiv.arrowCongr p.symm (Equiv.refl C)
  have eq : (flat K P (s ∘ p)).submatrix e e = flat K P s := by
    ext x y
    have t : join (s ∘ p) (e x) (e y) = join s x y ∘ p := rfl
    simp only [submatrix_apply, flat, of_apply, t, h]
  exact (rank_submatrix _ e e).symm.trans (congrArg Matrix.rank eq)

end Mettapedia.Combinatorics.WitnessRigidity.ColourCut
