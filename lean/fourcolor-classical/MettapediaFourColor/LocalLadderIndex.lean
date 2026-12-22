import MettapediaFourColor.LocalSixConnectivity
import MettapediaFourColor.LocalHistory
import MettapediaFourColor.LocalPad
import Mathlib.Tactic.FinCases

/-! # Two folded ladders on a tube

Number the meridians starting at the north fold. The southern cap
uses the reflected numbering with a six-place shift. From either cap
the two breaks in the far cap lie near opposite ends of the ladder. -/
namespace FourColor.Augment.Local.Ladder
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
attribute [local instance] Classical.propDecidable
variable {k : ℕ}

def m (k : ℕ) := 6*k+24
def h (k : ℕ) := 2*k+12
abbrev I (k : ℕ) := Fin (2*m k)
abbrev J (k : ℕ) := Fin (m k)
abbrev Row (k : ℕ) := Fin (h k + 1)
abbrev X (k : ℕ) := Fin (m k - 2)
abbrev Y (k : ℕ) := Fin (m k - 3)
abbrev T := Fin 3

theorem wide (k : ℕ) : 24 ≤ m k := by unfold m; omega
@[simp] theorem even (k : ℕ) : m k % 2 = 0 := by unfold m; omega

def swap (j : I k) : I k :=
  ⟨if j.val < 6 then 5 - j.val else 2*m k + 5 - j.val,by have := wide k; split <;> omega⟩
def localAt (b : Bool) (j : I k) : I k := if b then swap j else j
def splitAt (j : I k) : Bool := decide (m k ≤ j.val)
def foldAt (j : I k) : J k :=
  ⟨if j.val < m k then j.val else 2*m k - 1 - j.val,by split <;> omega⟩
def ray (q : Bool) (i : J k) : I k :=
  ⟨if q then 2*m k - 1 - i.val else i.val,by split <;> omega⟩
def col (b q : Bool) (i : J k) := localAt b (ray q i)
def endAt (k : ℕ) (b : Bool) : Row k := ⟨if b then h k else 0, by split <;> omega⟩

@[simp] theorem swap_swap (j : I k) : swap (swap j) = j := by
  apply Fin.ext
  have := wide k
  simp only [swap]
  split_ifs <;> omega

@[simp] theorem local_local (b : Bool) (j : I k) : localAt b (localAt b j) = j := by
  cases b <;> simp [localAt]

theorem local_inj (b : Bool) : Function.Injective (localAt (k := k) b) :=
  Function.LeftInverse.injective (local_local b)

@[simp] theorem halves (q : Bool) (i : J k) : splitAt (ray q i) = q := by
  cases q <;> simp [splitAt,ray]
  omega

@[simp] theorem place (q : Bool) (i : J k) : foldAt (ray q i) = i := by
  apply Fin.ext
  simp only [foldAt,ray]
  split_ifs <;> omega

@[simp] theorem restore (j : I k) : ray (splitAt j) (foldAt j) = j := by
  apply Fin.ext
  simp only [foldAt,ray,splitAt,decide_eq_true_eq]
  split_ifs <;> omega

@[simp] theorem local_col (b q : Bool) (i : J k) : localAt b (col b q i) = ray q i :=
  local_local _ _

theorem every (b : Bool) (j : I k) : ∃ q i, col b q i = j :=
  ⟨splitAt (localAt b j),foldAt (localAt b j),by simp [col]⟩

def prev (i : I k) : I k :=
  ⟨if i.val = 0 then 2*m k - 1 else i.val-1,by split <;> omega⟩
def next (i : I k) : I k :=
  ⟨if i.val+1 = 2*m k then 0 else i.val+1,by split <;> omega⟩

@[simp] theorem prev_next (j : I k) : prev (next j) = j := by
  apply Fin.ext
  by_cases e : j.val+1=2*m k
  · simp [prev,next,e]; omega
  simp [prev,next,e,-Fin.val_eq_zero_iff]

@[simp] theorem next_prev (j : I k) : next (prev j) = j := by
  apply Fin.ext
  simp only [prev,next]
  split_ifs <;> omega

theorem next_ne (j : I k) : next j ≠ j := by
  intro e
  have a := congrArg Fin.val e
  simp only [next] at a
  split_ifs at a <;> omega

theorem prev_ne (j : I k) : prev j ≠ j := by
  intro e
  exact next_ne j (by rw [← e,next_prev,e])

theorem skip (j : I k) : next j ≠ prev j := by
  have := wide k
  intro e
  have a := congrArg Fin.val e
  simp only [next,prev] at a
  split_ifs at a <;> omega

theorem reverse_next (j : I k) : swap (next j) = prev (swap j) := by
  apply Fin.ext
  have := wide k
  simp only [prev,next,swap]
  split_ifs <;> omega

theorem reverse_prev (j : I k) : swap (prev j) = next (swap j) := by
  have := reverse_next (prev j)
  simpa using (congrArg next this).symm

def east (t : ℕ) (j : I k) : Prop := t % 2 ≠ j.val % 2
def mate (t : ℕ) (j : I k) : I k := if east t j then next j else prev j

theorem east_next (t : ℕ) (j : I k) : east t (next j) ↔ ¬east t j := by
  simp only [east,next]
  split_ifs <;> omega

theorem east_prev (t : ℕ) (j : I k) : east t (prev j) ↔ ¬east t j := by
  simp only [east,prev]
  split_ifs <;> omega

theorem east_swap (t : ℕ) (j : I k) : east t (swap j) ↔ ¬east t j := by
  simp only [east,swap]
  split_ifs <;> omega

theorem east_mate (t : ℕ) (j : I k) : east t (mate t j) ↔ ¬east t j := by
  unfold mate
  split
  · exact east_next _ _
  exact east_prev _ _

@[simp] theorem mate_mate (t : ℕ) (j : I k) : mate t (mate t j) = j := by
  unfold mate at *
  split <;> simp_all [east_next,east_prev]

theorem mate_ne (t : ℕ) (j : I k) : mate t j ≠ j := by
  unfold mate
  split
  · exact next_ne _
  exact prev_ne _

theorem mate_flip (t : ℕ) (j : I k) : mate t (swap j) = swap (mate t j) := by
  simp only [mate,east_swap]
  split_ifs <;> simp [reverse_prev,reverse_next]

theorem mates {t u : ℕ} (a : t % 2 = u % 2) (j : I k) : mate t j = mate u j := by
  unfold mate; split_ifs <;> first | rfl | unfold east at *; omega

theorem mate_shift (t : ℕ) (j : I k) : mate (t+1) j ≠ mate t j := by
  have e : east (t+1) j ↔ ¬east t j := by unfold east; omega
  unfold mate
  split_ifs <;> first | tauto | exact skip _ | exact (skip _).symm

end
end FourColor.Augment.Local.Ladder
