import MettapediaFourColor.LocalCrownTour

/-!
# Finite histories with an explicit low-water mark

Only the frame witnesses and small sets of changed edges are supplied.
Legality, support, path length bounds and the running record are checked.
-/
namespace FourColor.Augment.Local.Crown
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192

abbrev Code := ℕ × ℕ
def read (u : Code) := row u.1 u.2

structure Action where
  next : Code
  center : X
  touched : Patch

def check (p : Policy) (target : Code) : Code → ℕ → List Action → Bool
  | u, l, [] => decide (u = target ∧ l = cost (read u))
  | u, l, t::ts =>
      let a := read u
      let b := read t.next
      decide (Valid b ∧ edit p a b t.center t.touched ∧
        cost b ≤ l + 2 * p.spare ∧ (p.strict = true → cost b < cost a)) &&
      check p target t.next (min l (cost b)) ts

theorem replay {p : Policy} {a b : Code} {l : ℕ} (u : Valid (read a)) (v : Valid (read b))
    (ts : List Action) (h : check p b a l ts = true) :
    Relation.ReflTransGen (advance p) (⟨read a,u⟩,l) (⟨read b,v⟩,cost (read b)) := by
  induction ts generalizing a l with
  | nil =>
    change decide (a = b ∧ l = cost (read a)) = true at h
    rw [decide_eq_true_eq] at h
    obtain ⟨rfl,rfl⟩ := h
    exact .refl
  | cons t ts ih =>
    change (decide (Valid (read t.next) ∧ edit p (read a) (read t.next) t.center t.touched ∧
      cost (read t.next) ≤ l + 2 * p.spare ∧
      (p.strict = true → cost (read t.next) < cost (read a))) &&
      check p b t.next (min l (cost (read t.next))) ts) = true at h
    rw [Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨w,e,s,z⟩,r⟩ := h
    exact .head ⟨⟨t.center,t.touched,e⟩,rfl,s,z⟩ (ih w r)

def entry : Code :=
  (3637353433323130222827252624232921201118171615141312191003080206050409070100,216749620878)

theorem entry_ok : Valid (read entry) := by decide +kernel

def start : Tile := ⟨read entry,entry_ok⟩

end FourColor.Augment.Local.Crown
