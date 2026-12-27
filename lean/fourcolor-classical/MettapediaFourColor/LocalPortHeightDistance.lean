import MettapediaFourColor.LocalPortHeightWalk

/-!
# The shortest odd walk controls the height

Walks avoid the marked edge. They can start at either end and
end at either end, including the starting end. Repeated vertices
are allowed. The bit is true precisely for odd length.
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {V : Type} {G : SimpleGraph V} {x y i j : V} {n d : ℕ} {w : V → ℤ}
  {b : Bool}

inductive Route (G : SimpleGraph V) (x y : V) : V → Bool → ℕ → Prop
  | start {v} : v = x ∨ v = y → Route G x y v false 0
  | step {u v b n} : Route G x y u b n → G.Adj u v → s(u, v) ≠ s(x, y) →
      Route G x y v (!b) (n+1)

def Far (G : SimpleGraph V) (x y : V) (d : ℕ) :=
  ∀ i n, i = x ∨ i = y → Route G x y i true n → d ≤ n

theorem Route.mod_two (p : Route G x y i b n) : n % 2 = b.toNat := by
  induction p with
  | start => rfl
  | @step u v b n _ _ _ ih => cases b <;> simp at ih ⊢ <;> omega

theorem Gauge.travel (g : Gauge G x y d w) (p : Route G x y i b n) :
    (d : ℤ) ≤ 2 * n + if b then -w i else w i := by
  induction p with
  | start h => rcases h with rfl | rfl <;> simp [g.left,g.right]
  | @step u v b n _ e ne ih =>
    have := g.slope u v e ne
    cases b <;> simp at ih ⊢ <;> omega

theorem Gauge.far (g : Gauge G x y d w) : Far G x y d := by
  intro i n hi h
  have t := g.travel h
  have e : w i = d := hi.elim (fun a => a ▸ g.left) fun a => a ▸ g.right
  simp only [e,ite_true] at t
  omega

def Arrive (G : SimpleGraph V) (x y : V) (d : ℕ) (i : V) (b : Bool) (n : ℕ) :=
  n = d ∨ Route G x y i b n

open scoped Classical in
def distance (G : SimpleGraph V) (x y : V) (d : ℕ) (i : V) (b : Bool) : ℕ :=
  Nat.find (show ∃ n, Arrive G x y d i b n from ⟨d,.inl rfl⟩)

theorem arrived (G : SimpleGraph V) (x y : V) (d : ℕ) (i : V) (b : Bool) :
    Arrive G x y d i b (distance G x y d i b) := by
  classical
  exact Nat.find_spec (show ∃ n, Arrive G x y d i b n from ⟨d,.inl rfl⟩)

theorem shortest (h : Arrive G x y d i b n) : distance G x y d i b ≤ n := by
  classical
  exact Nat.find_min' (show ∃ m, Arrive G x y d i b m from ⟨d,.inl rfl⟩) h

theorem along (d : ℕ) (e : G.Adj i j) (ne : s(i, j) ≠ s(x, y)) (b : Bool) :
    distance G x y d j (!b) ≤ distance G x y d i b + 1 := by
  rcases arrived G x y d i b with t|t
  · rw [t]
    exact (shortest (.inl rfl : Arrive G x y d j (!b) d)).trans (Nat.le_succ d)
  exact shortest (.inr (t.step e ne))

def signed (G : SimpleGraph V) (x y : V) (d : ℕ) (i : V) : ℤ :=
  (distance G x y d i true : ℤ) - distance G x y d i false

theorem Far.exists_height (h : Far G x y d) : Gauge G x y d (signed G x y d) := by
  have same (i : V) (b : i = x ∨ i = y) : signed G x y d i = d := by
    have e : distance G x y d i false ≤ 0 := shortest (.inr (.start b))
    have z : distance G x y d i true ≤ d := shortest (.inl rfl)
    have l : d ≤ distance G x y d i true :=
      (arrived G x y d i true).elim (fun k => k.ge) (h i _ b)
    unfold signed
    omega
  refine ⟨same x (.inl rfl),same y (.inr rfl),?_⟩
  intro i j e ne
  have r : s(j, i) ≠ s(x, y) := by rw [Sym2.eq_swap]; exact ne
  have u := along d e ne false
  have v := along d e ne true
  have s := along d e.symm r false
  have t := along d e.symm r true
  simp only [Bool.not_true,Bool.not_false] at *
  unfold signed
  omega

theorem gauge_iff : (∃ w, Gauge G x y d w) ↔ Far G x y d :=
  ⟨fun ⟨_,h⟩ => h.far,fun h => ⟨_,h.exists_height⟩⟩

end
end FourColor.Augment.Local.Port.Height
