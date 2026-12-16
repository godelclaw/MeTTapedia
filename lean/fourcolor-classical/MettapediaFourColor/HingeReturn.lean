import MettapediaFourColor.FiveRingExterior
import MettapediaFourColor.HingeFive

/-!
# Four added rows suffice for a fixed exterior

A pentagonal rim can come back to itself after any number of steps
from four on. This gives one-way reconstruction from a shorter run.
The two independent end words in the seven-band classification require
a stronger statement.
-/
namespace FourColor.FiveRingReturn
open FiveCylinder FiveBandPalette

theorem Run.append {a b c : Word} {m n : ℕ} (u : Run m a b) (v : Run n b c) :
    Run (m+n) a c := by
  induction v with
  | start => exact u
  | step _ last ih => exact (ih u).step last

namespace Loop

def root (t : Bool) : Word := ![0,1,0,2,if t then 1 else 3]

def code : Color → Colour
  | .c0 => 0
  | .c1 => 1
  | .c2 => 2
  | .c3 => 3

def decode : Colour → Color := ![.c0,.c1,.c2,.c3]

def spin (a : Word) : Word := fun i => code (HingeFive.shift (decode (a i)))

private theorem four (t : Bool) : Run 4 (root t) (root t) := by
  let a := root t
  let b := spin a
  let c := spin b
  let d := spin c
  have edges : joins a b ∧ joins b c ∧ joins c d ∧ joins d a := by
    unfold joins rim
    cases t <;> decide +kernel
  obtain ⟨ab,bc,cd,da⟩ := edges
  exact ((((Run.start ab.1).step ab).step bc).step cd).step da

private theorem five (t : Bool) : Run 5 (root t) (root t) := by
  let a := root t
  let b : Word := ![3,2,3,0,2]
  let c : Word := ![1,0,2,3,0]
  let d : Word := ![3,1,0,1,2]
  let e : Word := ![2,3,2,3,0]
  have edges : joins a b ∧ joins b c ∧ joins c d ∧ joins d e ∧ joins e a := by
    unfold joins rim
    cases t <;> decide +kernel
  obtain ⟨ab,bc,cd,de,ea⟩ := edges
  exact (((((Run.start ab.1).step ab).step bc).step cd).step de).step ea

private theorem sixBands (t : Bool) : Run 6 (root t) (root t) := by
  let a := root t
  let b : Word := ![3,2,3,0,2]
  let c : Word := ![1,0,2,1,0]
  let d : Word := ![2,1,3,2,3]
  let e : Word := ![3,0,1,0,1]
  let f : Word := ![2,3,2,3,0]
  have edges : joins a b ∧ joins b c ∧ joins c d ∧ joins d e ∧ joins e f ∧ joins f a := by
    unfold joins rim
    cases t <;> decide +kernel
  obtain ⟨ab,bc,cd,de,ef,fa⟩ := edges
  exact ((((((Run.start ab.1).step ab).step bc).step cd).step de).step ef).step fa

private theorem seven (t : Bool) : Run 7 (root t) (root t) := by
  let a := root t
  let b : Word := ![3,2,3,0,2]
  let c : Word := ![0,1,2,3,1]
  let d : Word := ![2,3,1,0,3]
  let e : Word := ![1,2,3,2,0]
  let f : Word := ![3,1,0,1,2]
  let g : Word := ![2,3,2,3,0]
  have edges : joins a b ∧ joins b c ∧ joins c d ∧ joins d e ∧ joins e f ∧
      joins f g ∧ joins g a := by
    unfold joins rim
    cases t <;> decide +kernel
  obtain ⟨ab,bc,cd,de,ef,fg,ga⟩ := edges
  exact (((((((Run.start ab.1).step ab).step bc).step cd).step de).step ef).step fg).step ga

theorem repeatable (t : Bool) {n : ℕ} (size : 4 ≤ n) : Run n (root t) (root t) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n ≤ 7
    · interval_cases n
      · exact four t
      · exact five t
      · exact sixBands t
      · exact seven t
    have path := (ih (n-4) (by omega) (by omega)).append (four t)
    rwa [Nat.sub_add_cancel size] at path

theorem arbitrary {n : ℕ} {a : Word} (size : 4 ≤ n) (ha : rim a) : Run n a a := by
  obtain ⟨j,t,p,g,eq⟩ := normal ha
  have seed : Run n (shape t base) (shape t base) := by
    cases t
    · exact repeatable false size
    · have h := ((repeatable true size).relabel (p := (1,0,2,3))
        (by decide +kernel)).rotate 4
      have e : readAt (paint (1,0,2,3) ∘ root true) 4 = shape true base := by
        funext i
        fin_cases i <;> rfl
      rwa [e] at h
  have h := (seed.relabel g).rotate (-j)
  rwa [repaint_shape,show repaint p base = p from rfl,← eq,read_read,add_neg_cancel,read_zero] at h

theorem from_one {n : ℕ} {a b : Word} (size : 4 ≤ n) (e : joins a b) : Run (n+1) a b :=
  (arbitrary size e.1).step e

/-- A one-band colouring that cannot be extended across four bands
at the same registration. Thus the threshold for one-way lifting is sharp. -/
theorem sharp :
    let a : Word := ![0,1,0,1,2]
    let b : Word := ![2,3,2,0,3]
    joins a b ∧ ¬ Run 4 a b := by
  intro a b
  refine ⟨by unfold joins rim; decide +kernel,?_⟩
  intro h
  obtain ⟨f,l,r,_,edge⟩ := row_chain.mp h
  have start : joins a (f 1) := by rw [← l]; exact edge 0
  have final : joins (f 3) b := by rw [← r]; exact edge 3
  have plus : side 0 (f 2 1) = true :=
    force_side (i := 1) (t := false) (edge 1)
      (force_side (i := 1) (t := true) start rfl rfl)
      (force_side (i := 2) (t := true) start rfl rfl)
  have minus : side 0 (f 2 1) = false :=
    back_side (i := 0) (t := true) (edge 2)
      (back_side (i := 4) (t := false) final rfl rfl)
      (back_side (i := 0) (t := false) final rfl rfl)
  exact Bool.false_ne_true (minus.symm.trans plus)

open FiveCylinderPalette in
/-- The failed registration actually occurs on the capped spheres.
Only the two rims are frozen in the larger map. -/
theorem capped :
    ∃ C : (G 0).Coloring Colour, ¬∃ D : (G 3).Coloring Colour,
      row D 0 = row C 0 ∧ row D (Fin.last 4) = row C (Fin.last 1) := by
  let a : Word := ![0,1,0,1,2]
  let b : Word := ![2,3,2,0,3]
  let c : V 0 → Colour := fun v => match v with
    | .inl (r,i) => if r = 0 then a i else b i
    | .inr top => if top then 1 else 3
  have fit : Fits c := by
    refine ⟨?_,?_,?_⟩
    · change cap 3 a
      unfold cap
      decide +kernel
    · change cap 1 b
      unfold cap
      decide +kernel
    · intro r
      fin_cases r
      exact sharp.1
  refine ⟨assemble c fit,?_⟩
  rintro ⟨D,l,r⟩
  have path : Run 4 a b := by
    apply row_chain.mpr
    refine ⟨row D,l,r,?_,(fits D).2.2⟩
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact ((fits D).2.2 (Fin.last 3)).2.1
    · exact ((fits D).2.2 j).1
  exact sharp.2 path

end Loop

namespace Ports

variable {E : Type*} (p : Ports E) (G : SimpleGraph E)

/-- Both rings and every other exterior vertex retain their actual colours. -/
theorem insert_rows {n m : ℕ} (size : 4 ≤ m) (C : (p.graph G n).Coloring Colour) :
    ∃ D : (p.graph G (m+n)).Coloring Colour, ∀ x : E, D (.inl x) = C (.inl x) := by
  let c : G.Coloring Colour :=
    .mk (fun x => C (.inl x)) (fun {x y} h =>
      C.valid ⟨fun eq => h.ne (Sum.inl.inj eq),.inl (.outside x y h)⟩)
  have run := (p.readback G (n := n) c).mp ⟨C,fun _ => rfl⟩
  exact (p.readback G c).mpr ((Loop.arbitrary size run.ends.1).append run)

end Ports
end FourColor.FiveRingReturn
