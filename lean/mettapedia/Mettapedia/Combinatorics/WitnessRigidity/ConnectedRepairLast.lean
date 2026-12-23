import Mettapedia.Combinatorics.WitnessRigidity.ConnectedRepairBasics

/-!
# Following an earlier clock while keeping the last drift at most one
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.ConnectedRepair
open Finset PathRepair
open scoped Classical
variable {n k b i r d L : ℕ} {x y z : Clock}


def Fixed (n : ℕ) (x y : Clock) :=
  fine n x ∧ fine n y ∧ x 0 = y 0 ∧ Near n x y

abbrev Smooth (n : ℕ) := Relation.TransGen (Fixed n)

def setLast (n : ℕ) (x : Clock) (a : ℤ) := fun j => if j = n+1 then a else x j

def aligned (n : ℕ) (x : Clock) := setLast n x (2*x n)

def line (a : ℤ) : Clock := fun i => a*2^i

theorem steady (a : ℤ) (n : ℕ) : fine n (line a) := by
  intro i _
  simp [drift,line,pow_succ,mul_left_comm,mul_comm]

theorem past (x : Clock) (a : ℤ) (hi : i ≤ n) : setLast n x a i = x i := by
  simp [setLast,show i ≠ n+1 by omega]

theorem last_fine {a : ℤ} (hx : fine n x) (h : (a-2*x n).natAbs ≤ 1) :
    fine (n+1) (setLast n x a) := by
  intro j hj
  by_cases he : j = n
  · subst j
    rw [drift,past _ _ le_rfl]
    simpa [setLast] using h
  rw [drift,past _ _ (by omega),past _ _ (by omega)]
  exact hx _ (by omega)

theorem aligned_fine (hx : fine n x) : fine (n+1) (aligned n x) :=
  last_fine hx (by simp)

theorem same_prefix (hx : fine (n+1) x) (hy : fine (n+1) y)
    (hh : ∀ i ≤ n, x i = y i) (hd : (y (n+1)-x (n+1)).natAbs ≤ 1) :
    Fixed (n+1) x y :=
  ⟨hx,hy,hh 0 (Nat.zero_le _),⟨n+1,le_rfl,hd,fun j hj he => hh j (by omega)⟩⟩

theorem follow {a : ℤ} (h : Fixed n x y)
    (hx : (a-2*x n).natAbs ≤ 1) (hy : (a-2*y n).natAbs ≤ 1) :
    Fixed (n+1) (setLast n x a) (setLast n y a) := by
  obtain ⟨hl,hr,he,i,hi,hu,ha⟩ := h
  refine ⟨last_fine hl hx,last_fine hr hy,by simpa [setLast],⟨i,by omega,?_,?_⟩⟩
  · rwa [past _ _ hi,past _ _ hi]
  intro j hj hji
  by_cases hh : j = n+1
  · simp [setLast,hh]
  rw [past _ _ (by omega),past _ _ (by omega)]
  exact ha j (by omega) hji

end Mettapedia.Combinatorics.WitnessRigidity.ConnectedRepair
