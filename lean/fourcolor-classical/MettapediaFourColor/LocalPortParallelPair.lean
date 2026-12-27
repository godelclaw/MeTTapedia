import MettapediaFourColor.LocalPortParallelInterval

/-!
# The two pairs may move separately or together
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord
open Crown (ink)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {k : ℕ} [NeZero k]

abbrev Axis := Ink × Ink × Ink
def axes : List Axis := [(ink 1,ink 2,ink 3),(ink 2,ink 1,ink 3),(ink 3,ink 1,ink 2)]

def Legal (a : Ink) (f : Ink → Ink) :=
  (∀ x, f x = x ∨ f x = x+a) ∧
  ∀ x y, bit a x = bit a y → f x ≠ x → f y ≠ y

theorem pairs (s : Axis) (h : s ∈ axes) :
    s.1 ≠ 0 ∧ code 0 < code s.1 ∧ code s.2.1 < code s.2.2 ∧
    Legal s.1 (tau 0 s.1) ∧ Legal s.1 (tau s.2.1 s.2.2) ∧
    Legal s.1 (tau s.2.1 s.2.2 ∘ tau 0 s.1) := by
  simp only [axes,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl <;> unfold Legal <;> decide +kernel

omit [NeZero k] in
theorem fit (w : Word k) (i j : Fin k) {a : Ink} {f : Ink → Ink}
    (h : Legal a f) : Dual.Fits w (adjust w i j f) a i j i j := by
  constructor
  · intro x
    by_cases b : Dual.between i j x
    · simpa only [adjust,ite_eq_left b] using h.1 (w x)
    exact .inl (ite_eq_right b)
  intro x y moved fixed eq same _
  by_cases b : Dual.between i j x
  · rw [adjust,ite_eq_left b] at moved
    rw [adjust,ite_eq_left (same.mp b)] at fixed
    exact h.2 _ _ eq moved fixed
  exact moved (ite_eq_right b)

/-- A gap changes side when its two ends fall in different pairs. -/
def turn (a : Ink) (i : Fin k) :=
  (cell i 0 ||| cell i a) ^^^ (cell (i+1) 0 ||| cell (i+1) a)

theorem read_turn (w : Word k) (hw : w 0 = 0) (a : Ink) (ha : a ≠ 0) (i : Fin k) :
    Read (turn a i) w ↔ Turn w a i := by
  have xb (s t : ℕ) : Read (s ^^^ t) w ↔ ¬ (Read s w ↔ Read t w) := by
    unfold Read
    rw [Nat.testBit_xor]
    cases (s.testBit (addr w)) <;> cases (t.testBit (addr w)) <;> decide
  simp only [turn,xb,read_or,read_cell w hw,Turn]
  exact (show ∀ x y a : Ink, a ≠ 0 → ((¬ (x = 0 ∨ x = a ↔ y = 0 ∨ y = a)) ↔
    bit a x ≠ bit a y) by decide +kernel) _ _ _ ha

def answer (s : Axis) (i j : Fin k) (m : ℕ) :=
  let l := gap i j
  let v := pass l s.2.1 s.2.2 m
  v ||| pass l 0 s.1 (m ||| v)

theorem answer_sound {w : Word k} (hw : w 0 = 0) {s : Axis} (h : s ∈ axes)
    (i j : Fin k) {m : ℕ} (yes : Read (answer s i j m) w) :
    ∃ t, t 0 = 0 ∧ Read m t ∧ Dual.Fits w t s.1 i j i j := by
  obtain ⟨_,u,v,l,r,b⟩ := pairs s h
  have zero (f) : adjust w i j f 0 = 0 := (zero_unchanged _ _ _ _).trans hw
  rw [answer,read_or,read_gap w hw i j v,read_gap w hw i j u,read_or,
    read_gap _ (zero _) i j v,nested] at yes
  rcases yes with m|m|m
  · exact ⟨_,zero _,m,fit _ _ _ r⟩
  · exact ⟨_,zero _,m,fit _ _ _ l⟩
  exact ⟨_,zero _,m,fit _ _ _ b⟩

end
end FourColor.Augment.Local.Port.Wheel.Parallel
