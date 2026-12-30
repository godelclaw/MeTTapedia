import MettapediaFourColor.LocalPortRibbonCross

/-!
# Combining the two responses realizes all six boundary values
-/
namespace FourColor.Augment.Local.Port.Vertex.Tally.Ribbon
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open Port.Dual Dual.Moment RimWord
open Crown (ink)
namespace Joint
variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {z : Fin 6 → W} {w : Word 6}
  {a : Ink} {i j : Fin 6} {kind left : Bool}

variable {A : Type*} [AddCommGroup A]

/-- At each site, the middle colours give the initial value and
the two possible switches correct the values at opposite ends. -/
def entry (u x y v : A) (m l r : Ink) : A :=
  ((if m = ink 1 then x else 0) - (if m = 0 then x else 0) +
   ((if m = ink 2 then y else 0) - (if m = 0 then y else 0))) +
  ((if l = ink 2 then u + x + y else 0) - (if m = ink 2 then u + x + y else 0)) +
  ((if r = ink 1 then v + x + y else 0) - (if m = ink 1 then v + x + y else 0))

def values (kind : Bool) (u x y v : A) : Fin 6 → A :=
  ![u,x,y,v,if kind then -(v + y) else y,if kind then -(u + x) else x]

theorem entries (kind : Bool) (u x y v : A) (j : Fin 6) :
    entry u x y v (face kind j) (wing kind true j) (wing kind false j) =
      values kind u x y v j := by
  have data (k l : Bool) : wing k l =
      if k then (if l then ![ink 2,ink 1,ink 2,0,ink 1,0] else
        ![0,ink 1,ink 2,ink 1,0,ink 2])
      else (if l then ![ink 2,ink 1,ink 2,0,ink 2,ink 1] else
        ![0,ink 1,ink 2,ink 1,ink 2,ink 1]) := by
    funext j
    cases k <;> cases l <;> fin_cases j <;> rfl
  rw [data,data]
  have z : ink 1 ≠ 0 := by decide +kernel
  have t : ink 2 ≠ 0 := by decide +kernel
  have w : ink 1 ≠ ink 2 := by decide +kernel
  cases kind <;> fin_cases j <;>
    simp [entry,values,face,z,t,w,t.symm,z.symm,w.symm] <;> abel

def Mark (p : W → Ink) (i : W) := p i = ink 3

def RangeAt (H : SimpleGraph W) (p : W → Ink) (z : Fin 6 → W) (kind : Bool)
    (A : Type*) [AddCommGroup A] :=
  ∀ u x y v : A, ∃ f : W → A, TriangleSums H (Mark p) f ∧
    f ∘ z = values kind u x y v

theorem single (d : Divides H z) (e : ∀ i, H.Adj (z i) (z (i + 1)))
    (ok : Vertex.Proper H p) (row : p ∘ z = face kind)
    (no : ∀ q, Vertex.Step H p q → ¬ Chamber.Fill (q ∘ z)) :
    RangeAt H p z kind A := by
  intro u x y v
  obtain ⟨l,hl,lf,le⟩ := respond d e row true no
  obtain ⟨r,hr,rf,re⟩ := respond d e row false no
  have base : ∀ i, p i = ink 3 ↔ Mark p i := fun _ => Iff.rfl
  have zero : (0 : Ink) ≠ ink 3 := by decide +kernel
  have one : ink 1 ≠ ink 3 := by decide +kernel
  have two : ink 2 ≠ ink 3 := by decide +kernel
  have mid := (balance ok ok base base one zero x).add (balance ok ok base base two zero y)
  have a := balance (route_proper ok (.single hl)) ok lf base two two (u + x + y)
  have b := balance (route_proper ok (.single hr)) ok rf base one one (v + x + y)
  refine ⟨fun i => entry u x y v (p i) (l i) (r i), (mid.add a).add b, ?_⟩
  funext j
  change entry u x y v ((p ∘ z) j) ((l ∘ z) j) ((r ∘ z) j) = _
  rw [row,le,re]
  exact entries _ _ _ _ _ _

/-- Two fields can have completely different fourth-colour classes.
The two tests of triangle sums are made on their own exteriors. -/
def Separate (H : SimpleGraph W) (p q : W → Ink) (z : Fin 6 → W) (A : Type*)
    [AddCommGroup A] :=
  ∀ t : Fin 6 → A, ∃ f g : W → A, TriangleSums H (Mark p) f ∧
    TriangleSums H (Mark q) g ∧ ∀ j, f (z j) + g (z j) = t j

theorem joint (m : RangeAt H p z true A) (n : RangeAt H q z false A) :
    Separate H p q z A := by
  intro t
  obtain ⟨f,h,e⟩ := m (t 1 - t 5) 0 0 (t 2 - t 4)
  obtain ⟨g,k,l⟩ := n (t 0 - (t 1 - t 5)) (t 1) (t 2) (t 3 - (t 2 - t 4))
  refine ⟨f,g,h,k,fun j => ?_⟩
  change (f ∘ z) j + (g ∘ z) j = _
  rw [e,l]
  fin_cases j <;> simp [values]

theorem split (d : Divides H z) (e : ∀ i, H.Adj (z i) (z (i + 1)))
    (a : Vertex.Proper H p) (b : Vertex.Proper H q)
    (s : p ∘ z = face true) (t : q ∘ z = face false)
    (no : ∀ r, (Vertex.Step H p r ∨ Vertex.Step H q r) → ¬ Chamber.Fill (r ∘ z)) :
    Separate H p q z A :=
  joint (single d e a s (fun r j => no r (.inl j)))
    (single d e b t (fun r j => no r (.inr j)))

end Joint

end
end FourColor.Augment.Local.Port.Vertex.Tally.Ribbon
