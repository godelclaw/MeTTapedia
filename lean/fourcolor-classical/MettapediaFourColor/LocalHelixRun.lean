import MettapediaFourColor.LocalMirrorGraph

/-! # Walking with two consecutive colours

Each step appends one colour different from both colours of the
current ordered pair. A pin can also forbid a colour on one parity.
A return in four steps preserves both the joint boundary and the
phase of every restriction. -/
namespace FourColor.Augment.Local.Helix
open SimpleGraph
set_option backward.isDefEq.respectTransparency false
variable {n d l r s : ℕ}

abbrev Colour := Fin 4
abbrev Pair := Colour × Colour
abbrev Mask := ℕ → Colour → Bool

def spin (x : Colour) : Colour := ![1,2,0,3] x

def turn (p : Pair) : Pair := (spin p.1, spin p.2)

def Step (a b : Pair) :=
  a.1 ≠ a.2 ∧ a.2 = b.1 ∧ a.1 ≠ b.2 ∧ b.1 ≠ b.2

instance (a b : Pair) : Decidable (Step a b) := by unfold Step; infer_instance

structure Run (T : Mask) (n : ℕ) (a b : Pair) (v : ℕ → Pair) : Prop where
  left : v 0 = a
  right : v n = b
  step : ∀ i, i < n → Step (v i) (v (i+1))
  test : ∀ i, i < n → T (i%2) (v i).1 = true

def Can (T : Mask) (n : ℕ) (a b : Pair) := ∃ v, Run T n a b v

variable {T U : Mask} {a b c : Pair} {v w : ℕ → Pair}

def splice (n : ℕ) (v w : ℕ → Pair) (i : ℕ) := if i < n then v i else w (i-n)

theorem Run.join (p : Run T r a b v) (q : Run U s b c w) :
    let z := splice r v w
    z 0 = a ∧ z r = b ∧ z (r+s) = c ∧
    (∀ i, i < r+s → Step (z i) (z (i+1))) ∧
    (∀ i, i < r → T (i%2) (z i).1 = true) ∧
    (∀ i, i < s → U (i%2) (z (r+i)).1 = true) := by
  let z := splice r v w
  have high (i) (h : r ≤ i) : z i = w (i-r) := ite_eq_right (by omega)
  have low (i) (h : i ≤ r) : z i = v i := by
    rcases h.eq_or_lt with h|h
    · subst i; rw [high r le_rfl,Nat.sub_self,p.right,q.left]
    exact ite_eq_left h
  have add (i) : z (r+i) = w i := by rw [high _ (by omega),Nat.add_sub_cancel_left]
  refine ⟨(low _ (by omega)).trans p.left,(low _ le_rfl).trans p.right,
    (add _).trans q.right,?_,?_,?_⟩
  · intro i h
    change Step (z i) (z (i+1))
    by_cases t : i < r
    · rw [low _ (by omega),low _ (by omega)]
      exact p.step i t
    rw [high _ (by omega),high _ (by omega),show i+1-r=i-r+1 by omega]
    exact q.step _ (by omega)
  · intro i h
    change T _ (z i).1 = true
    rw [low _ (by omega)]
    exact p.test i h
  intro i h
  change U _ (z (r+i)).1 = true
  rw [add]
  exact q.test i h

theorem Can.repeat_four (p : Can T 4 a a) (q : Can T n a b) (k : ℕ) :
    Can T (n+4*k) a b := by
  induction k with
  | zero => simpa
  | succ k ih =>
    obtain ⟨v,f⟩ := p
    obtain ⟨w,g⟩ := ih
    obtain ⟨h,_,j,m,u,t⟩ := f.join g
    rw [show n+4*(k+1)=4+(n+4*k) by omega]
    refine ⟨_,h,j,m,?_⟩
    intro i hi
    by_cases e : i < 4
    · exact u i e
    simpa only [show (i-4)%2=i%2 by omega,show 4+(i-4)=i by omega] using t (i-4) (by omega)

def frame (u : List Colour) (i : ℕ) : Pair := (u[i]?.getD 0, u[i+1]?.getD 0)

def Valid (T : Mask) (n : ℕ) (a b : Pair) (u : List Colour) :=
  u.length = n + 2 ∧ frame u 0 = a ∧ frame u n = b ∧
    ∀ i : Fin n, Step (frame u i.val) (frame u (i.val+1)) ∧ T (i.val%2) (frame u i.val).1 = true

instance (m : ℕ) (u : List Colour) : Decidable (Valid T m a b u) := by
  unfold Valid
  infer_instance

theorem Can.word {u : List Colour} (f : Valid T n a b u) : Can T n a b :=
  ⟨frame u, f.2.1, f.2.2.1,fun i h => (f.2.2.2 ⟨i,h⟩).1, fun i h => (f.2.2.2 ⟨i,h⟩).2⟩

def front (e : ℕ) (h : Colour) : Mask := fun i z =>
  decide ((i = 0 → z ≠ 1) ∧ (i = e → spin z ≠ h))

def rear (e : ℕ) (h : Colour) : Mask := fun i z =>
  decide ((i = e → z ≠ 1) ∧ (i = 1 → z ≠ h))

def Pieces (e r s : ℕ) :=
  ∃ (a b : Pair), a.1 = 0 ∧ b.1 ≠ 3 ∧ Can (front e b.1) r a b ∧
    Can (rear e b.1) s b (turn a)

end FourColor.Augment.Local.Helix
