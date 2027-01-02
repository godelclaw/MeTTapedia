import Mettapedia.Combinatorics.WitnessRigidity.BinaryCutMessage

/-!
# Rectangular covers, unambiguous partitions and fooling sets
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BinaryCut
open Finset Matrix JointRank
open scoped Classical

variable {X Y I K : Type*} [Field K] [Fintype I]

def Boxes (R : X → Y → Prop) (n : ℕ) (unique : Prop) :=
  ∃ (L : Fin n → X → Prop) (D : Fin n → Y → Prop),
    (∀ x y, R x y ↔ ∃ i, L i x ∧ D i y) ∧
    (unique → ∀ i j x y, L i x → D i y → L j x → D j y → i = j)

abbrev Cover (R : X → Y → Prop) (n : ℕ) := Boxes R n False
abbrev Partition (R : X → Y → Prop) (n : ℕ) := Boxes R n True

variable {R : X → Y → Prop} {n : ℕ} {u : Prop}

theorem certify (L : I → X → Prop) (D : I → Y → Prop)
    (fits : ∀ x y, R x y ↔ ∃ i, L i x ∧ D i y)
    (uniq : u → ∀ i j x y, L i x → D i y → L j x → D j y → i = j) :
    Boxes R (Fintype.card I) u := by
  let e := Fintype.equivFin I
  refine ⟨L ∘ e.symm,D ∘ e.symm,?_,?_⟩
  · intro x y
    rw [fits]
    exact ⟨fun ⟨i,h⟩ => ⟨e i,by simpa only [Function.comp_apply,Equiv.symm_apply_apply] using h⟩,
      fun ⟨j,h⟩ => ⟨e.symm j,h⟩⟩
  intro t i j x y a b c d
  exact e.symm.injective (uniq t _ _ x y a b c d)

theorem fooling (x : I → X) (y : I → Y) (diag : ∀ i, R (x i) (y i))
    (cross : ∀ i j, R (x i) (y j) → R (x j) (y i) → i = j)
    (h : Boxes R n u) : Fintype.card I ≤ n := by
  obtain ⟨L,D,ok,_⟩ := h
  choose f a b using fun i => (ok _ _).mp (diag i)
  have inj : Function.Injective f := by
    intro i j e
    apply cross i j
    · exact (ok _ _).mpr ⟨f i,a i,by rw [e]; exact b j⟩
    exact (ok _ _).mpr ⟨f j,a j,by rw [← e]; exact b i⟩
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f inj

theorem partition_rank (K : Type*) [Field K] [Fintype Y] (h : Partition R n) :
    (table K R).rank ≤ n := by
  obtain ⟨L,D,ok,uniq⟩ := h
  let A := table K (fun x i => L i x)
  let B := table K D
  have eq : table K R = A * B := by
    ext x y
    rw [Matrix.mul_apply]
    by_cases h : R x y
    · obtain ⟨i,a,b⟩ := (ok _ _).mp h
      rw [Fintype.sum_eq_single i]
      · simp [A,B,a,b,h,table]
      intro j ne
      by_cases c : L j x
      · have d : ¬ D j y := fun d => ne (uniq trivial _ _ x y c d a b)
        simp [B,d,table]
      simp [A,c,table]
    rw [sum_eq_zero]
    · simp [h,table]
    intro i _
    by_cases a : L i x
    · have b : ¬D i y := fun b => h ((ok _ _).mpr ⟨i,a,b⟩)
      simp [B,b,table]
    simp [A,a,table]
  rw [eq]
  exact (rank_mul_le_left ..).trans (A.rank_le_card_width.trans_eq (Fintype.card_fin _))

end Mettapedia.Combinatorics.WitnessRigidity.BinaryCut
