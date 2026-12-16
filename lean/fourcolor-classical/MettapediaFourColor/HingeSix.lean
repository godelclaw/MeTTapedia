import MettapediaFourColor.HingeFanWord
import MettapediaFourColor.CappedBandCapEdges

/-!
# An inscribed triangle restores the one-row reduction at width six

Draw a triangle through the even ports on each rim. Its three colours
determine a name for every colour on that shore. The odd ports can then
be ignored, since each avoids its two neighbours. The far shore uses
the inverse palette cycle. The same row works on either side, with a
three-cycle of the palette for taller strips.
-/
namespace FourColor.SixRing
open FiveRingReturn

abbrev Column := Fin 6
abbrev Word := Column → Colour
def rim (a : Word) : Prop := ∀ i, a i ≠ a (i + 1)
def joins (a b : Word) : Prop :=
  rim a ∧ rim b ∧ ∀ i, b i ≠ a i ∧ b i ≠ a (i + 1)

def triangle (a : Word) : Prop :=
  rim a ∧ a 0 ≠ a 2 ∧ a 0 ≠ a 4 ∧ a 2 ≠ a 4

def middle : Word := ![1,0,2,1,0,2]

def tick : Fan.Palette where
  toFun := ![1,2,0,3]
  invFun := ![2,0,1,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

theorem pulse : joins middle (tick ∘ middle) := by
  unfold joins rim
  decide +kernel

theorem repaint {a b : Word} (h : joins a b) (p : Fan.Palette) : joins (p ∘ a) (p ∘ b) :=
  ⟨fun i => p.injective.ne (h.1 i), fun i => p.injective.ne (h.2.1 i),
   fun i => ⟨p.injective.ne (h.2.2 i).1, p.injective.ne (h.2.2 i).2⟩⟩

theorem both {a : Word} (h : triangle a) :
    ∃ p : Fan.Palette, joins (p ∘ a) middle ∧ joins middle (tick.symm ∘ p ∘ a) := by
  let p := Fan.name (a 0) (a 4) (a 2)
  obtain ⟨zero,two,one⟩ := Fan.names _ _ _ h.2.2.1 h.2.1 h.2.2.2.symm
  have shape : p ∘ a = ![0,p (a 1),1,p (a 3),2,p (a 5)] := by
    funext i
    fin_cases i
    · exact zero
    · rfl
    · exact one
    · rfl
    · exact two
    · rfl
  have proper : rim (p ∘ a) := fun i => p.injective.ne (h.1 i)
  refine ⟨p,?_⟩
  rw [shape] at proper ⊢
  exact (by unfold joins rim; decide +kernel :
    ∀ x y z : Colour, rim ![0,x,1,y,2,z] →
      joins ![0,x,1,y,2,z] middle ∧ joins middle (tick.symm ∘ ![0,x,1,y,2,z])) _ _ _ proper

def phase : ℕ → Fan.Palette
  | 0 => Equiv.refl _
  | n+1 => tick.trans (phase n)

inductive Run : ℕ → Word → Word → Prop where
  | start {a} : rim a → Run 0 a a
  | step {n a b c} : Run n a b → joins b c → Run (n+1) a c

theorem through {a : Word} (h : joins a middle) (n : ℕ) :
    Run (n+1) a (phase n ∘ middle) := by
  induction n with
  | zero => exact (Run.start h.1).step h
  | succ n ih => exact ih.step (repaint pulse (phase n))

theorem bridge {a b : Word} (ha : triangle a) (hb : triangle b) (n : ℕ) :
    ∃ p q : Fan.Palette, Run (n+2) (p ∘ a) (q ∘ b) := by
  obtain ⟨p,enter,_⟩ := both ha
  obtain ⟨q,_,leave⟩ := both hb
  exact ⟨p,(q.trans tick.symm).trans (phase n),(through enter n).step (repaint leave (phase n))⟩

theorem row_chain {n : ℕ} {a b : Word} : Run n a b →
    ∃ f : Fin (n+1) → Word, f 0 = a ∧ f (Fin.last n) = b ∧
      (∀ j, rim (f j)) ∧ ∀ i : Fin n, joins (f i.castSucc) (f i.succ) := by
  · intro h
    induction h with
    | start r => exact ⟨fun _ => _,rfl,rfl,fun _ => r,fun i => Fin.elim0 i⟩
    | @step n a b c _ edge ih =>
      obtain ⟨f,first,last,rings,bands⟩ := ih
      refine ⟨Fin.snoc f c,?_,by simp,?_,?_⟩
      · change Fin.snoc (α := fun _ => Word) f c (Fin.castSucc (0 : Fin (n+1))) = a
        rw [Fin.snoc_castSucc,first]
      · intro j
        refine Fin.lastCases ?_ (fun i => ?_) j
        · simpa using edge.2.1
        · simpa using rings i
      · intro j
        refine Fin.lastCases ?_ (fun i => ?_) j
        · rw [Fin.snoc_castSucc,Fin.succ_last,Fin.snoc_last,last]
          exact edge
        · rw [Fin.snoc_castSucc,Fin.succ_castSucc,Fin.snoc_castSucc]
          exact bands i

def cycle : Equiv.Perm Column := FiniteAntiprism.cycle 1
theorem no_fixed (i : Column) : cycle i ≠ i := FiniteAntiprism.no_fixed 1 i
theorem no_two (i : Column) : cycle (cycle i) ≠ i := FiniteAntiprism.no_two 1 i
theorem cyclic (i j : Column) : cycle.SameCycle i j := FiniteAntiprism.cyclic 1 i j

theorem cycle_apply (i : Column) : cycle i = i+1 := by
  simp [cycle,FiniteAntiprism.cycle,finRotate_apply]
end FourColor.SixRing
