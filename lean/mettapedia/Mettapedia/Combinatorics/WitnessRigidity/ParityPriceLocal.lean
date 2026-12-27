import Mettapedia.Combinatorics.WitnessRigidity.ParityPriceMass

/-!
# The finite obligations use the forced cells of one or three directions

The score is the full weight in units of four and five. There is no
rounding when converting the two half-budget thresholds.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ParityPrice
open Finset MirrorPrice
open scoped Classical

variable {I X : Type*}

noncomputable section

variable {K : Type*} (P : Split six K)

def raw (i : D) := total (P.extended faithful) wt i

def higher (i : D) := 2 * max (side (P.extended faithful) wt i true)
  (side (P.extended faithful) wt i false)

variable [Fintype K]

def regular (i : D) := ∀ b, P.num i b = 3

/-- External finite check on colourings of the two halves of the five-cube. -/
structure Local : Prop where
  three : ∀ i, regular P i → 752 ≤ raw P i
  mixed : ∀ i b, P.num i b = 3 → P.num i (!b) = 4 → 648 ≤ raw P i ∧ 720 ≤ higher P i

/-- External finite check on disjoint low-price triples. -/
def Triangles : Prop :=
  ∀ i j k, i ≠ j → i ≠ k → j ≠ k → regular P i → regular P j → regular P k →
    raw P i ≤ raw P j → raw P j ≤ raw P k →
    raw P i + raw P j + 2 * raw P k ≤ 3056 →
    ∀ r ∉ ({i,j,k} : Finset D), ∀ b, ∃ U : Finset Word, U.card = 4 ∧ P.clique {i,j,k} r b U

def block (i : D) (b : Bool) : Side :=
  sideOf (P.live i b) (fun k => (P.group i k).card) ((P.sizes i b).trans (half true i b))

theorem amount (i : D) (b : Bool) : (block P i b).area = side P.chart unit i b :=
  (P.square i b).symm

theorem included (i : D) (b : Bool) :
    4 * (block P i b).area ≤ side (P.extended faithful) wt i b := by
  rw [amount]
  unfold side
  rw [mul_sum]
  have sub : ((P.chart.part i).filter fun z => P.chart.row i z = b) ⊆
      ((P.extended faithful).part i).filter fun z => (P.extended faithful).row i z = b :=
    fun z h => mem_filter.mpr ⟨P.base i (mem_filter.mp h).1,(mem_filter.mp h).2⟩
  apply le_trans _ (sum_le_sum_of_subset (f := wt) sub)
  exact sum_le_sum fun z _ => by simp [unit,wt]

def data (H : Local P) (i : D) : Axis where
  rows := block P i
  price := raw P i
  high := higher P i
  base := by
    rw [raw,← sides,mul_add]
    exact Nat.add_le_add (included P i true) (included P i false)
  choose b := by
    have q := included P i b
    unfold higher
    cases b <;> omega
  three ht hf := H.three i (by rintro (_|_); exact hf; exact ht)
  mixed b := H.mixed i b

theorem total_area (H : Local P) (i : D) :
    (data P H i).area = total P.chart unit i := by
  rw [← sides,← amount,← amount]
  rfl

theorem sides_three (H : Local P) (i : D) (h : ∀ b, 3 ≤ ((data P H i).rows b).n)
    (e : i ∈ stable (data P H)) : regular P i := by
  obtain ⟨u,v⟩ := (data P H i).three_each h (mem_filter.mp e).2
  rintro (_|_)
  · exact v
  · exact u

end

end Mettapedia.Combinatorics.WitnessRigidity.ParityPrice
