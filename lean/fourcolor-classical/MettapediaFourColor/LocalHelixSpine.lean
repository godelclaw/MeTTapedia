import MettapediaFourColor.LocalHelixFold

/-! # Recognition from the widths of the fans

A staircase joining two paths has one common neighbour on the right
for each step on the left. The first fan reaches step d. All remaining
rows before the last have at most two right neighbours. The last fan
has at most d + 2. Counting forces the entire staircase. -/
namespace FourColor.Augment.Local.Helix
open SimpleGraph
set_option backward.isDefEq.respectTransparency false
variable {n d l r s : ℕ}

structure Stair (n d : ℕ) where
  height : ℕ → ℕ
  first : ∀ i, i ≤ d → height i = 0
  next : ∀ i, i + 1 < n → height (i+1) ≤ height i + 1
  last : n ≤ height (n-1) + d + 1
  long : d < n

namespace Stair

def touches (S : Stair n d) (i j : ℕ) :=
  i ≤ n ∧ j ≤ n ∧ (0 < i → S.height (i-1) ≤ j) ∧ (i < n → j ≤ S.height i)

theorem progress (S : Stair n d) {i j : ℕ} (a : i ≤ j) (b : j < n) :
    S.height j + i ≤ S.height i + j := by
  induction j, a using Nat.le_induction with
  | base => exact le_rfl
  | succ k h ih =>
    have := S.next k b
    specialize ih (by omega)
    omega

theorem determined (S : Stair n d) (i : ℕ) (h : i < n) :
    S.height i = i - d := by
  by_cases a : i ≤ d
  · rw [S.first _ a]
    omega
  have x := S.progress (i := d) (by omega) h
  have y := S.progress (i := i) (j := n-1) (by omega) (by omega)
  have := S.last
  rw [S.first _ le_rfl] at x
  omega

theorem contact (S : Stair n d) (i j : ℕ) :
    S.touches i j ↔ i ≤ n ∧ j ≤ n ∧ Contact n d i j := by
  have := S.long
  constructor
  · rintro ⟨a,b,c,e⟩
    refine ⟨a,b,?_⟩
    unfold Contact
    by_cases h : i = 0
    · have u := S.determined i (by omega)
      specialize e (by omega)
      omega
    have u := S.determined (i-1) (by omega)
    specialize c (by omega)
    rcases a.eq_or_lt with r|r
    · omega
    have v := S.determined i r
    specialize e r
    omega
  rintro ⟨a,b,c⟩
  unfold Contact at c
  refine ⟨a,b,fun h => ?_,fun h => ?_⟩
  · rw [S.determined _ (by omega)]
    omega
  rw [S.determined _ h]
  omega

def regular (h : d < n) : Stair n d :=
  ⟨fun i => i-d, fun _ _ => by omega,fun _ _ => by omega,by omega,h⟩

end Stair

abbrev Arm := Fin 3
abbrev Point (n : ℕ) := Arm × Fin (n+1)
def succ (a : Arm) : Arm := a+1
def rename (a : Arm) (x : Colour) : Colour := spin^[a.val] x

theorem rotate (a : Arm) (x : Colour) : rename (succ a) x = rename a (spin x) :=
  (show ∀ a x, rename (succ a) x = rename a (spin x) by decide +kernel) a x

theorem inj (a : Arm) : Function.Injective (rename a) := spin_inj.iterate a.val

def Adjacent (L : Arm → Stair n d) (u v : Point n) :=
  (u.1 = v.1 ∧ u.2.val + 1 = v.2.val) ∨
    (v.1 = succ u.1 ∧ (L u.1).touches u.2.val v.2.val)

def graph (L : Arm → Stair n d) := SimpleGraph.fromRel (Adjacent L)

def paint (f : ℕ → Colour) (p : Point n) := rename p.1 (f p.2.val)

theorem Fit.apart {f : ℕ → Colour} (t : Fit n d f) (L : Arm → Stair n d)
    {u v : Point n} (e : Adjacent L u v) : paint f u ≠ paint f v := by
  unfold paint
  rcases e with ⟨a,b⟩|⟨a,b⟩
  · rw [← a,← b]
    exact (inj _).ne (t.line _ (by omega))
  rw [a,rotate]
  obtain ⟨i,j,k⟩ := ((L u.1).contact _ _).mp b
  exact (inj _).ne (t.cross _ _ i j k)

def Fit.solution {f : ℕ → Colour} (t : Fit n d f) (L : Arm → Stair n d) :
    (graph L).Coloring Colour :=
  SimpleGraph.Coloring.mk (paint f) fun e =>
    ((fromRel_adj _ _ _).mp e).2.elim (t.apart L) (fun h => (t.apart L h).symm)

theorem coloured (L : Arm → Stair n d) (hd : 2 ≤ d) : (graph L).Colorable 4 := by
  obtain ⟨_,u⟩ := fit n hd
  exact ⟨u.solution L⟩

end FourColor.Augment.Local.Helix
