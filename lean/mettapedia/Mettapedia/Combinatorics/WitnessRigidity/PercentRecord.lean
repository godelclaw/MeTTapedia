import Mettapedia.Combinatorics.WitnessRigidity.PercentScale

/-!
# A finite record of all prices at fixed block boundaries
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PercentRead
open Finset CrossRead CrossMass SkipLaw SkipTrace SkipEdge SkipSparse SkipLoad
open scoped Classical

noncomputable section

variable {I B : Type*} [Fintype I] [Fintype B] {G : I → I → Prop} {k : ℕ}
variable {A K T S : Finset I} {D : B → Finset I} {i j : I} {p : I × I}
variable {d : B → Block I} {x : Bits I} {side : I → Bool} {a c : B} {t : Bool}

variable {C : Type*} [Fintype C] {paint : I × I → C}

variable {z ε : ℝ}

variable [Nonempty I]

/-- Four counts for each ordered pair and each induced matching or arm color. -/
abbrev Record (n : ℕ) (B C : Type*) :=
  B × B × (C ⊕ Bool) → let M := Fin ((n+1)^3); M × M × M × M

def siteIndex (S : Finset I) : Fin ((Fintype.card I+1)^3) :=
  ⟨S.card, by nlinarith [card_le_univ S,Nat.zero_le (Fintype.card I ^ 3)]⟩

def arcIndex (H : Finset (I × I)) : Fin ((Fintype.card I+1)^3) :=
  ⟨H.card, by
    have hh := card_le_univ H
    rw [Fintype.card_prod] at hh
    nlinarith [Nat.zero_le (Fintype.card I ^ 3)]⟩

def endIndex (H : Finset (I × I)) (S : Finset I) : Fin ((Fintype.card I+1)^3) :=
  ⟨onArc H S, by
    have hh := card_le_univ H
    rw [Fintype.card_prod] at hh
    have he : onArc H S ≤ H.card + H.card :=
      Nat.add_le_add (card_filter_le _ _) (card_filter_le _ _)
    nlinarith [Nat.zero_le (Fintype.card I ^ 3)]⟩

def record (G : I → I → Prop) (side : I → Bool) (paint : I × I → C)
    (d : B → Block I) (x : Bits I) : Record (Fintype.card I) B C
  | (a,c,.inl j) =>
    let H := palette G paint j
    (arcIndex (tests G H d a c x),endIndex H (resting G d a c x),
      arcIndex (lit G H d a c x),arcIndex (spent G H d a c x))
  | (a,c,.inr t) =>
    let S := shared d a c x
    (siteIndex (usable G side d x a c t),
      siteIndex (S.filter fun i => x i = true ∧ side i = t),
      siteIndex (S.filter fun i => Live G x i ∧ side i = t),siteIndex (hot G side t x S))

variable {y : Bits I}

omit [Fintype C] in
theorem edge_profile (hy : Pass d y)
    (he : record G side paint d y = record G side paint d x) (a c : B) (j : C) :
    let H := palette G paint j
    Profile G H d a c (tests G H d a c x).card (onArc H (resting G d a c x))
      (lit G H d a c x).card (spent G H d a c x).card y := by
  have hh := congrFun he (a,c,Sum.inl j)
  simp only [record,Prod.mk.injEq,arcIndex,endIndex,Fin.mk.injEq] at hh
  exact ⟨hy,hh.1,hh.2.1.le,hh.2.2.1.le,hh.2.2.2.le⟩

omit [Fintype C] in
theorem arm_profile (hs : Across G side) (hy : Pass d y)
    (he : record G side paint d y = record G side paint d x) (a c : B) (t : Bool) :
    let S := shared d a c x
    ArmProfile G d a c side t (usable G side d x a c t).card
      (onSide side t x S) (idle G side t x S) (hot G side t x S).card y := by
  have hh := congrFun he (a,c,Sum.inr t)
  simp only [record,Prod.mk.injEq,siteIndex,Fin.mk.injEq] at hh
  exact ⟨hy,hh.1 ▸ realize hs d y a c t,hh.2.1,hh.2.2.1,hh.2.2.2.le⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.PercentRead
