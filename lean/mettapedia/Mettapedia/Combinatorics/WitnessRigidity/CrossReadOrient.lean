import Mettapedia.Combinatorics.WitnessRigidity.CrossReadTail

/-!
# A family of forced zeros indexed only by omitted readings
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CrossRead
open Finset CrossMass
open scoped Classical

variable {I A B : Type*}

noncomputable section

def Choice (L : Reader I A) (R : Reader I B) (a : A) (b : B)
    (F : Bits I → Prop) (i : I) (y : Bits I) :=
  ∃ z, F z ∧ SameGap L R a b z y ∧ z i = true

def Quiet (a : I) (y : Bits I) : ℝ := if y a = true then 0 else 1

def zeroTest (d : Bits I → Prop) (i j : I) (y : Bits I) : ℝ :=
  if d y then Quiet j y else Quiet i y

variable {x y z : Bits I} {L : Reader I A} {R : Reader I B} {a : A} {b : B}
    {E : A → B → Prop} {edge : I → I → Prop} {i j k : I}
variable {p : Bits I → A} {s : Bits I → B} {w : Bits I → ℝ}

def side (L : Reader I A) (R : Reader I B) (E : A → B → Prop)
    (p : Bits I → A) (s : Bits I → B) (w : Bits I → ℝ) (x : Bits I) (i : I) :=
  Choice L R (p x) (s x) (Partners E p s w x) i

theorem Slice.zero (h : Slice edge L R E p s w) (hs : Separate L R E)
    (hy : Partners E p s w x y) (hi : i ∈ L.reads (p x)) (hj : j ∈ R.reads (s x))
    (he : edge i j) : zeroTest (side L R E p s w x i) i j y = 1 := by
  unfold zeroTest
  split
  · next hd =>
    obtain ⟨z,hz,hg,hz'⟩ := hd
    have hh := h.toSound.mixed hs hz.2 hy.2 (h.follow z hz.1) (h.follow y hy.1) hg hi hj he hz'
    exact ite_eq_right hh
  · next hd =>
    have hh : y i ≠ true := fun hu => hd ⟨y,hy,fun _ _ _ => rfl,hu⟩
    exact ite_eq_right hh

theorem Choice.fixed {F : Bits I → Prop} (h : SameGap L R a b y z) :
    Choice L R a b F i y ↔ Choice L R a b F i z := by
  constructor
  · rintro ⟨v,hv,he,hi⟩
    exact ⟨v,hv,fun j hl hr => (he j hl hr).trans (h j hl hr),hi⟩
  · rintro ⟨v,hv,he,hi⟩
    exact ⟨v,hv,fun j hl hr => (he j hl hr).trans (h j hl hr).symm,hi⟩

theorem zero_pos (d : Bits I → Prop) (i j : I) (y : Bits I) :
    0 ≤ zeroTest d i j y := by unfold zeroTest Quiet; split_ifs <;> norm_num

def Away (i j : I) (f : Bits I → ℝ) :=
  ∀ x y, (∀ a, a ≠ i → a ≠ j → x a = y a) → f x = f y

def Chance [Fintype I] (m : Bits I → ℝ) (i j : I) (t : ℝ) :=
  ∀ f, (∀ x, 0 ≤ f x) → Away i j f →
    (∑ x, m x * (Quiet i x * f x)) ≤ t * ∑ x, m x * f x

theorem Chance.selected [Fintype I] {m : Bits I → ℝ} {t : ℝ}
    (hi : Chance m i j t) (hj : Chance m j i t)
    {d : Bits I → Prop} (hd : ∀ x y, (∀ a, a ≠ i → a ≠ j → x a = y a) → (d x ↔ d y))
    {f : Bits I → ℝ} (hf : ∀ x, 0 ≤ f x) (h : Away i j f) :
    (∑ x, m x * (zeroTest d i j x * f x)) ≤ t * ∑ x, m x * f x := by
  let g (x : Bits I) := if d x then 0 else f x
  let g' (x : Bits I) := if d x then f x else 0
  have hg : Away i j g := fun x y he => by simp [g,hd x y he,h x y he]
  have hg' : Away j i g' := by
    intro x y he
    have hh := fun a hx hy => he a hy hx
    simp [g',hd x y hh,h x y hh]
  have hu := add_le_add (hi g (by intro x; unfold g;split;exact le_rfl;exact hf _) hg)
    (hj g' (by intro x;unfold g';split;exact hf _;exact le_rfl) hg')
  rw [← sum_add_distrib,← mul_add,← sum_add_distrib] at hu
  refine le_trans (le_of_eq (sum_congr rfl fun x _ => ?_)) (hu.trans_eq ?_)
  · by_cases hx : d x <;> simp [hx,g,g',zeroTest]
  · exact congrArg (t * ·) (sum_congr rfl (fun x _ => by by_cases hx : d x <;> simp [g,g',hx]))

end

end Mettapedia.Combinatorics.WitnessRigidity.CrossRead
