import Mettapedia.Combinatorics.WitnessRigidity.CrossReadReader

/-!
# One hidden center forces two readings on a crossing pair
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CrossRead
open Finset CrossMass
open scoped Classical

variable {I A B : Type*}

noncomputable section

structure SkippedStar (edge : I → I → Prop) (L : Reader I A) (R : Reader I B)
    (a : A) (b : B) (i j k : I) : Prop where
  left : edge i k
  right : edge j k
  unseenL : k ∉ L.reads a
  unseenR : k ∉ R.reads b
  first : i ∉ R.reads b
  second : j ∉ L.reads a

def Paired (L : Reader I A) (R : Reader I B) (p : Bits I → A)
    (s : Bits I → B) (x : Bits I) := Fits L (p x) x ∧ Fits R (s x) x

variable {x y z : Bits I} {L : Reader I A} {R : Reader I B} {a : A} {b : B}
    {E : A → B → Prop} {edge : I → I → Prop} {i j k : I}
variable {p : Bits I → A} {s : Bits I → B} {w : Bits I → ℝ}

theorem SkippedStar.double (t : SkippedStar edge L R (p x) (s x) i j k)
    (h : Sound edge L R E) (hx : Cross E p s x y)
    (hy : Paired L R p s y) (hi : y i = true) (hj : y j = true) :
    Blocks L (p y) k ∧ Blocks R (s y) k := by
  constructor
  · have hh := h.force hx.2 t.left (hy.1.not_blocked hi) (fun hb => t.first hb.1)
    exact hh.resolve_right (fun hb => t.unseenR hb.1)
  · have hh := h.force hx.1 t.right (fun hb => t.second hb.1) (hy.2.not_blocked hj)
    exact hh.resolve_left (fun hb => t.unseenL hb.1)

def Hits (f g : A → I) (y : Bits I) (a : A) := y (f a) = true ∧ y (g a) = true

variable {J : Type*} [Fintype J] {u v c : J → I}

def Overlaps [Fintype I] (L : Reader I A) (R : Reader I B) (a : A) (b : B) :=
  univ.filter (fun i => Blocks L a i ∧ Blocks R b i)

theorem charge [Fintype I] (h : Sound edge L R E) (hx : Cross E p s x y)
    (hy : Paired L R p s y) (hc : Function.Injective c)
    (hs : ∀ j, SkippedStar edge L R (p x) (s x) (u j) (v j) (c j)) :
    (univ.filter (Hits u v y)).card ≤ (Overlaps L R (p y) (s y)).card := by
  apply card_le_card_of_injOn c _ hc.injOn
  intro j hj
  obtain ⟨hl,hr⟩ := (mem_filter.mp hj).2
  exact mem_filter.mpr ⟨mem_univ _,(hs j).double h hx hy hl hr⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.CrossRead
