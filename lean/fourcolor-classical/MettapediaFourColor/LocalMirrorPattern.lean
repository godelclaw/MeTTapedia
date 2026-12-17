import MettapediaFourColor.LocalMirror

/-!
# One seam word for caps at different angles

Write 3 once, repeat 0 1 0 2 and end with 0 1. Read 3 1 3 2
periodically along each spine, skipping a single 3 when passing
the distinguished rim position. All calculations are modulo four
after one wrap on the ring.
-/
namespace FourColor.Augment.Local.Mirror

def tone (z : ℤ) : Colour :=
  if z = 0 then 3 else if z % 4 = 0 then 2 else if z % 4 = 2 then 1 else 0

def seam (m : ℤ) : Word := fun i => tone (i % span m)
def stripe (z : ℤ) : Colour :=
  if z % 4 = 1 then 1 else if z % 4 = 3 then 2 else 3

def phase (m s j : ℤ) : ℤ :=
  if s = m then j-m else if j ≤ s then j-s+1 else j-s+2

def spine (m s : ℤ) : Word := fun j => stripe (phase m s j)

def Angle (m s : ℤ) : Prop :=
  s = m ∨ (-1 ≤ s ∧ s ≤ m-3 ∧ s%2 = 1)

variable {m s : ℤ}

theorem distinct (i : ℤ) : tone i ≠ tone (i+1) := by
  unfold tone
  split_ifs <;> first | decide | omega

theorem seam_ok (hm : 4 ≤ m) : Rim m (seam m) := by
  refine ⟨by omega,fun _ _ h => congrArg tone h.eq,fun i => ?_⟩
  let k := span m
  have pos : 0 < k := by unfold k span; omega
  have low := Int.emod_nonneg i pos.ne'
  have high := Int.emod_lt_of_pos i pos
  change tone (i%k) ≠ tone ((i+1)%k)
  have a : (i+1)%k = (i%k+1)%k := by simp
  rw [a]
  by_cases h : i%k+1 < k
  · rw [Int.emod_eq_of_lt (by omega) h]; exact distinct _
  rw [show i%k+1=k by omega, Int.emod_self]
  unfold tone
  have n : 0 < i%k := by unfold k span at *; omega
  simp only [ite_eq_right n.ne',ite_true]
  split_ifs <;> decide

theorem stripe_ok (m s j : ℤ) : spine m s j ≠ spine m s (j+1) := by
  have step : ∀ a b, b = a+1 ∨ (a = 1 ∧ b = 3) → stripe a ≠ stripe b := by
    rintro a b (rfl|⟨rfl,rfl⟩)
    · unfold stripe
      split_ifs <;> first | decide | omega
    decide
  apply step
  unfold phase
  split_ifs <;> omega

/-- All spine contacts lie within one wrap of the chosen origin. -/
theorem read_near {z : ℤ} (lo : -span m < z) (hi : z ≤ span m) :
    seam m z = tone (if z < 0 then z+span m else if z = span m then 0 else z) := by
  unfold seam
  congr 1
  split
  · rw [← Int.emod_eq_of_lt (a := z+span m) (b := span m) (by omega) (by omega)]
    simp
  split
  · subst z; simp
  exact Int.emod_eq_of_lt (by omega) (by omega)

theorem avoid (u v : ℤ) (a : v = 0 → u % 2 = 1)
    (b : u % 4 = 1 → v % 4 ≠ 2) (c : u % 4 = 3 → v ≠ 0 → v % 4 ≠ 0) :
    stripe u ≠ tone v := by
  unfold stripe tone
  split_ifs <;> first | decide | omega

theorem touches (hm : 4 ≤ m) (even : m % 2 = 0) (ang : Angle m s)
    {j z : ℤ} (l : 0 ≤ j) (u : j < m)
    (touch : z = s + j + 2 ∨ z = s + j + 3 ∨ z = s - j ∨ z = s - j + 1 ∨
      j = m - 1 ∧ z = s + m + 3) : spine m s j ≠ seam m z := by
  have a : -1 ≤ s ∧ s ≤ m := by unfold Angle at ang; omega
  rw [read_near (by unfold span; omega) (by unfold span; omega)]
  apply avoid <;> unfold phase span Angle at * <;> split_ifs <;> omega

theorem mount (hm : 4 ≤ m) (even : m % 2 = 0) (ang : Angle m s) :
    Cap m s (seam m) (spine m s) := by
  refine ⟨fun j _ _ => stripe_ok _ _ j, fun j l u => ⟨?_,?_⟩,
    fun j l u => ⟨?_,?_⟩,?_⟩ <;> apply touches hm even ang <;> omega

end FourColor.Augment.Local.Mirror
