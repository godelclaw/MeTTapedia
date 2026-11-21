import MettapediaFourColor.TriangularLatticeLines
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card

/-!
# Every occupied lattice line supplies a directed boundary exit

Choose a point of maximal height on each line. Its next lattice step
leaves the finite support. Distinct line/direction pairs give distinct
actual exits, so their total count is bounded by the directed boundary.
-/
namespace FourColor.LatticeBoundarySupply

open TriangularLatticeLines

noncomputable section
attribute [local instance] Classical.propDecidable

def exits (S : Finset (ℤ × ℤ)) : Finset ((ℤ × ℤ) × ZMod 6) :=
  (S ×ˢ Finset.univ).filter fun e => e.1 + TriangularDirections.vector e.2 ∉ S

theorem mem_exits (S : Finset (ℤ × ℤ)) (p : ℤ × ℤ) (i : ZMod 6) :
    (p,i) ∈ exits S ↔ p ∈ S ∧ p + TriangularDirections.vector i ∉ S := by
  simp only [exits,Finset.mem_filter,Finset.mem_product,Finset.mem_univ,and_true]

theorem exists_exit (S : Finset (ℤ × ℤ)) (i : ZMod 6) (r : ℤ)
    (occupied : r ∈ S.image (line i)) :
    ∃ p : ℤ × ℤ, p ∈ S ∧ line i p = r ∧ p + TriangularDirections.vector i ∉ S := by
  let row := S.filter fun p => line i p = r
  have nonempty : row.Nonempty := by
    obtain ⟨p,member,same⟩ := Finset.mem_image.mp occupied
    exact ⟨p,Finset.mem_filter.mpr ⟨member,same⟩⟩
  obtain ⟨p,member,maximal⟩ := Finset.exists_max_image row (height i) nonempty
  have in_row := Finset.mem_filter.mp member
  refine ⟨p,in_row.1,in_row.2,?_⟩
  intro next_inside
  have next_row : p + TriangularDirections.vector i ∈ row :=
    Finset.mem_filter.mpr ⟨next_inside,(line_step i p).trans in_row.2⟩
  have bound := maximal _ next_row
  rw [height_step] at bound
  omega

abbrev Row (S : Finset (ℤ × ℤ)) (i : ZMod 6) := {r : ℤ // r ∈ S.image (line i)}

def chosen (S : Finset (ℤ × ℤ)) (i : ZMod 6) (r : Row S i) : ℤ × ℤ :=
  (exists_exit S i r.val r.property).choose

theorem chosen_spec (S : Finset (ℤ × ℤ)) (i : ZMod 6) (r : Row S i) :
    chosen S i r ∈ S ∧ line i (chosen S i r) = r.val ∧
      chosen S i r + TriangularDirections.vector i ∉ S :=
  (exists_exit S i r.val r.property).choose_spec

def supply (S : Finset (ℤ × ℤ)) : (Σ i : ZMod 6, Row S i) → {e // e ∈ exits S} :=
  fun ⟨i,r⟩ => ⟨(chosen S i r,i),(mem_exits S _ i).mpr
    ⟨(chosen_spec S i r).1,(chosen_spec S i r).2.2⟩⟩

theorem injective (S : Finset (ℤ × ℤ)) : Function.Injective (supply S) := by
  rintro ⟨i,r⟩ ⟨j,s⟩ same
  have directions : i = j := congrArg (fun e => e.val.2) same
  subst j
  apply congrArg (fun r : Row S i => (⟨i,r⟩ : Σ i : ZMod 6, Row S i))
  apply Subtype.ext
  have points := congrArg (fun e => e.val.1) same
  exact (chosen_spec S i r).2.1.symm.trans
    ((congrArg (line i) points).trans (chosen_spec S i s).2.1)

theorem line_count (S : Finset (ℤ × ℤ)) :
    (∑ i : ZMod 6, (S.image (line i)).card) ≤ (exits S).card := by
  have count := Fintype.card_le_of_injective (supply S) (injective S)
  simpa only [Fintype.card_sigma,Row,Fintype.card_coe] using count

theorem thirty (S : Finset (ℤ × ℤ))
    (wide : ∀ i : ZMod 6, 5 ≤ (S.image (line i)).card) : 30 ≤ (exits S).card := by
  have lower : (∑ _i : ZMod 6, (5 : ℕ)) ≤ ∑ i : ZMod 6, (S.image (line i)).card :=
    Finset.sum_le_sum (fun i _ => wide i)
  have total : (∑ _i : ZMod 6, (5 : ℕ)) = 30 := by decide
  rw [total] at lower
  exact lower.trans (line_count S)

end
end FourColor.LatticeBoundarySupply
