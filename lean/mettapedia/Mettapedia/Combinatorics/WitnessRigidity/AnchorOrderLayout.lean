import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderInternal

/-!
# Opposite skew on pairs of groups with common point labels
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
open Finset CrossRead AnchorGraph
open scoped Classical

noncomputable section

open scoped BigOperators

open Filter Topology SpokeFit PatternRate

variable {X Y K : Type*} {R : X → X → Prop} {c : X → X → ℝ} {a b n m : ℕ}


variable {H I : Type*}

variable {P : Type*} [LinearOrder P]

structure Layout (H P : Type*) where
  good : H → P → P → Prop
  refl : ∀ i p, good i p p
  sym : ∀ i p q, good i p q → good i q p
  swap : H → P → P → Prop
  sym_swap : ∀ i p q, swap i p q → swap i q p
  key : (P × P) ↪ ℕ

namespace Layout

variable (L : Layout H P)

def label (p q : P) := L.key (min p q,max p q)

theorem exchange (p q : P) : L.label p q = L.label q p := by
  simp only [label,min_comm p q,max_comm p q]

theorem unique {p q r s : P} (h : L.label p q = L.label r s) :
    p = r ∧ q = s ∨ p = s ∧ q = r := by
  have hh : (min p q,max p q) = (min r s,max r s) := L.key.injective h
  rcases le_total p q with hx|hx <;> rcases le_total r s with hy|hy <;>
    simp [hx,hy] at hh <;>
    tauto

def raw (p q : P) : ℤ :=
  if p = q then 0 else if p < q then 2^L.label p q else -(2^L.label p q)

theorem raw_flip (p q : P) : L.raw q p = -L.raw p q := by
  rcases lt_trichotomy p q with h|h|h
  · simp [raw,h,h.ne,h.ne',h.not_gt,L.exchange p q]
  · simp [raw,h]
  simp [raw,h,h.ne,h.ne',h.not_gt,L.exchange p q]

def offset (i : H) (p q : P) : ℤ := if L.swap i p q then -L.raw p q else L.raw p q

theorem offset_flip (i : H) (p q : P) : L.offset i q p = -L.offset i p q := by
  have h : L.swap i q p ↔ L.swap i p q := ⟨L.sym_swap _ _ _,L.sym_swap _ _ _⟩
  simp only [offset,h,L.raw_flip p q]
  split <;> rfl

theorem offset_abs (i : H) {p q : P} (hne : p ≠ q) :
    |L.offset i p q| = 2^L.label p q := by
  unfold offset raw
  split_ifs <;> simp_all [abs_of_nonneg]

def frame : Frame (H × P) H where
  group := Prod.fst
  good x y := x.1 = y.1 ∧ L.good x.1 x.2 y.2
  refl x := ⟨rfl,L.refl _ _⟩
  sym := by
    rintro ⟨i,p⟩ ⟨j,q⟩ ⟨h,hh⟩
    change i = j at h
    subst j
    exact ⟨rfl,L.sym _ _ _ hh⟩
  skew x y := if x.1 = y.1 then L.offset x.1 x.2 y.2 else 0
  flip := by
    rintro ⟨i,p⟩ ⟨j,q⟩
    by_cases h : i = j
    · subst j
      simp [L.offset_flip i p q]
    simp [h,Ne.symm h]
  index x y := L.label x.2 y.2
  unit := by
    rintro ⟨i,p⟩ ⟨j,q⟩ h hn
    change i = j at h
    subst j
    simpa using L.offset_abs i (show p ≠ q from fun e => hn (by rw [e]))
  separate := by
    rintro ⟨i,p⟩ ⟨j,q⟩ ⟨k,r⟩ ⟨l,s⟩ h1 h2 h3 h
    change i = j at h1
    change k = l at h2
    change i = k at h3
    subst j k l
    simpa using L.unique (p := p) (q := q) (r := r) (s := s) h

end Layout
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
