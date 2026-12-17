import MettapediaFourColor.LocalPolarCost
import MettapediaFourColor.LocalPolarFrozen

/-! One coordinate system starting at either star -/
namespace FourColor.Augment.Local.Polar
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
variable {n : ℕ}

def level (b : Bool) (x : V n) : ℕ := if b then n+4 - altitude x else altitude x

def row (n : ℕ) (b : Bool) (i : ℕ) (x : Slot) : V n :=
  if b then pin n (n-i) (!x.1) (-x.2) else pin n i x.1 x.2

def tip (n : ℕ) (b : Bool) (j : T) : V n := arm n b (if b then -j else j)

def upstream (n : ℕ) (b : Bool) : ℕ → Slot → V n
  | 0, (false,j) => tip n b j
  | 0, (true,j) => tip n b (j+1)
  | i+1, (false,j) => row n b i (true,j)
  | i+1, (true,j) => row n b i (false,j+1)

theorem row_height (b : Bool) {i : ℕ} (a : i ≤ n) (x : Slot) :
    level b (row n b i x) = i+2 := by
  cases b <;> simp [level,row,altitude,pin] <;> omega

theorem tip_height (n : ℕ) (b : Bool) (j : T) :
    level b (tip n b j) = 1 := by cases b <;> simp [level,tip,arm,altitude]

theorem before_height (b : Bool) {i : ℕ} (a : i ≤ n) (x : Slot) :
    level b (upstream n b i x) = i+1 := by
  rcases x with ⟨_|_,j⟩ <;> cases i with
  | zero => exact tip_height _ _ _
  | succ i => exact row_height _ (by omega : i ≤ n) _

theorem cap_height (n : ℕ) (b : Bool) : level b (pole n b) = 0 := by
  cases b <;> simp [level,pole,altitude]

theorem row_inj (n : ℕ) (b : Bool) (i : ℕ) : Function.Injective (row n b i) := by
  rintro ⟨x,j⟩ ⟨y,k⟩
  cases b <;> simp [row,pin]

theorem tip_inj (n : ℕ) (b : Bool) : Function.Injective (tip n b) := by
  intro j k
  cases b <;> simp [tip,arm]

theorem cap_adj (n : ℕ) (b : Bool) (t : T) : (graph n).Adj (pole n b) (tip n b t) :=
  ⟨if b then -t else t,rfl⟩

theorem rung_adj (b : Bool) {i : ℕ} (a : i ≤ n) (t : T) :
    (graph n).Adj (row n b i (false,t)) (row n b i (true,t)) := by
  refine ⟨1,?_⟩
  cases b <;> simp [row,lport a,rport (i := n-i) (Nat.sub_le n i)]

theorem wire_adj (b : Bool) {i : ℕ} (a : i ≤ n) (x : Slot) :
    (graph n).Adj (row n b i x) (upstream n b i x) := by
  refine ⟨if x.1 then 2 else 0,?_⟩
  have h := Nat.sub_le n i
  rcases x with ⟨d,t⟩
  cases b <;> cases d <;> simp [row,lport a,rport a,lport h,rport h]
  all_goals cases i <;>
    simp [upstream,tip,row,left,right,pin,sub_eq_add_neg,add_comm (-1 : T)] <;>
      split_ifs <;> simp_all <;> omega


theorem row_cases (b : Bool) {i : ℕ} (a : i ≤ n) {v : V n} (e : level b v = i + 2) :
    ∃ x, v = row n b i x := by
  rcases v with ⟨d,_|j⟩|⟨k,d,j⟩
  · cases b <;> cases d <;> simp [level,altitude] at e <;> omega
  · cases b <;> cases d <;> simp [level,altitude] at e <;> omega
  cases b
  · refine ⟨(d,j),?_⟩
    simp [level,altitude] at e
    simp [row,← e]
  refine ⟨(!d,-j),?_⟩
  simp [level,altitude] at e
  simp [row,pin,Fin.ext_iff]
  omega

theorem cap_cases (b : Bool) {v : V n} (h : level b v ≤ 1) :
    v = pole n b ∨ ∃ j, v = tip n b j := by
  rcases v with ⟨d,_|j⟩|⟨k,d,j⟩
  · cases b <;> cases d <;> first | exact .inl rfl | simp [level,altitude] at h
  · cases b <;> cases d
    · exact .inr ⟨j,rfl⟩
    · simp [level,altitude] at h
    · simp [level,altitude] at h
    · exact .inr ⟨-j,by simp [tip,arm]⟩
  cases b <;> simp [level,altitude] at h; omega

end
end FourColor.Augment.Local.Polar
