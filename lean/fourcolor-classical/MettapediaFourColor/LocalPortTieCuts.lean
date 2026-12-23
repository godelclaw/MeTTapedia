import MettapediaFourColor.LocalPortTieEnds

/-!
# The boundary left by a partial fan

Positions zero through n + 2 are the seams. The last three
positions are retained neighbours of the hub, in order R, B, L.
A cut can be used on either shore. We only exchange the chosen
pair of colours there, preserving all other colours.
-/
namespace FourColor.Augment.Local.Port.Wheel.Fan
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord
open Crown (ink)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
open Fin.NatCast
namespace Tie
local notation "A" => ink 1
local notation "B" => ink 2
local notation "C" => ink 3
variable {n : ℕ} {w : Word (n + 6)}

abbrev slot (n : ℕ) (i : ℕ) : Fin (n + 6) := i

def see (w : Word (n + 6)) (i : ℕ) := w (slot n i)

theorem index (i : ℕ) (lt : i < n + 6) : (slot n i).val = i := Nat.mod_eq_of_lt lt

theorem step (i : ℕ) : slot n i + 1 = slot n (i + 1) := by
  simp [slot]

def Ready (w : Word (n + 6)) := ∃ h : Ink,
  h ≠ see w (n + 3) ∧ h ≠ see w (n + 4) ∧ h ≠ see w (n + 5) ∧
  Joins (see w) h 0 (n + 2) (see w (n + 5)) (see w (n + 3))

structure Tied (w : Word (n + 6)) : Prop where
  stripe : EvenRow (see w) n
  turn : Side (see w (n + 1))
  seam : see w (n + 2) = B
  right : Side (see w (n + 3))
  mid : see w (n + 4) = B
  left : see w (n + 5) = A

/-- Under failure every cut has an actual return at which
all lifted choices still fail. -/
theorem hold (bad : ¬ Reaches Ready w) (a : Ink) (nz : a ≠ 0)
    (i : Fin (n + 6)) (t : Turn w a i) :
    ∃ j, GoodEnd w a i j ∧ ∀ v, Dual.Fits w v a i j i j → ¬ Reaches Ready v := by
  by_contra! h
  apply bad
  intro W _ H z ring p ok eq
  subst w
  obtain ⟨j,ne,y,m⟩ := ring p a i t
  obtain ⟨v,f,good⟩ := h j ⟨ne,y⟩
  obtain ⟨q,path,e⟩ := Dual.realize ok nz m m f
  obtain ⟨q',tail,out⟩ := good ring q (Vertex.route_proper ok path) e
  exact ⟨q',path.trans tail,out⟩

def paintOn (w : Word (n + 6)) (f : Ink → Ink) (S : Fin (n + 6) → Prop)
    [DecidablePred S] : Word (n + 6) :=
  fun i => if S i then f (w i) else w i

def Exchange (a : Ink) (f : Ink → Ink) :=
  (∀ t, f t = t ∨ f t = t + a) ∧
  ∀ c d, bit a c = bit a d → f c ≠ c → f d ≠ d

theorem moves {a : Ink} {f : Ink → Ink} (use : Exchange a f)
    {i j : Fin (n + 6)} {S : Fin (n + 6) → Prop} [DecidablePred S]
    (const : ∀ l r, (between i j l ↔ between i j r) → S l → S r) :
    Dual.Fits w (paintOn w f S) a i j i j := by
  constructor
  · intro l
    unfold paintOn
    split
    · exact use.1 _
    exact .inl rfl
  intro l r yes no eq side _
  unfold paintOn at yes no
  by_cases h : S l
  · rw [ite_eq_left h] at yes
    rw [ite_eq_left (const l r side h)] at no
    exact use.2 _ _ eq yes no
  exact yes (ite_eq_right h)

def trade (a x : Ink) := if x = 0 ∨ x = a then x else x + a
def release (a x : Ink) := if x = 0 ∨ x = a then x + a else x

theorem trade_ok (a : Ink) : Exchange a (trade a) := by
  revert a
  unfold Exchange
  decide +kernel

theorem release_ok (a : Ink) : Exchange a (release a) := by
  revert a
  unfold Exchange
  decide +kernel

end Tie
end
end FourColor.Augment.Local.Port.Wheel.Fan
