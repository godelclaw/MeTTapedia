import MettapediaFourColor.LocalPortRingJoint

/-!
# Three paths sharing both tips

All paths read the same two anchor names at the tips. Each has
a change of name somewhere. At most three paths cannot forbid
all four pairs of tip colours. The common choices are made
before recovering any of the interiors.
-/
namespace FourColor.Augment.Local.Port.Ring.Wire
open Mettapedia.GraphTheory.FourColor
variable {a : ℕ → Ink} {n i : ℕ} {s t u v : Ink}

variable {I : Type} {b c : Ink}

/-- A bundle of paths, indexed from position zero to the last site.
Only the tips are identified. The anchor at a tip is shared. -/
structure Bundle (I : Type) where
  last : I → ℕ
  name : I → ℕ → Ink
  left : Ink
  right : Ink
  left_ne : left ≠ 0
  right_ne : right ≠ 0
  begins : ∀ i, name i 0 = left
  ends : ∀ i, name i (last i) = right
  nonzero : ∀ i j, j ≤ last i → name i j ≠ 0
  changes : ∀ i, ¬Flat (name i) (last i)

namespace Bundle

variable (f : Bundle I)

def Fits (s t : Ink) :=
  Legal f.left s ∧ Legal f.right t ∧ ∀ i, Joins (f.name i) (f.last i) s t

def Shared :=
  ∃ (s t : Ink) (q : I → ℕ → Ink), Legal f.left s ∧ Legal f.right t ∧
    ∀ i, Open (f.name i) (f.last i) (q i) ∧ q i 0 = s ∧ q i (f.last i) = t

theorem shared_iff : f.Shared ↔ ∃ s t, f.Fits s t := by
  constructor
  · rintro ⟨x,y,q,l,r,h⟩
    exact ⟨x,y,l,r,fun i => ⟨q i,h i⟩⟩
  rintro ⟨x,y,l,r,h⟩
  unfold Joins at h
  choose q ok using h
  exact ⟨x,y,q,l,r,ok⟩

theorem pair_options (b : Ink) : ∃ h : Bool → Ink, Function.Injective h ∧ ∀ j, Legal b (h j) := by
  obtain ⟨x,k,_⟩ := other_end b 0
  obtain ⟨y,h,d⟩ := other_end b x
  refine ⟨fun j => if j then y else x,?_,?_⟩
  · intro j i
    cases j <;> cases i <;> simp [d,Ne.symm d]
  intro j
  cases j
  · exact k
  exact h

theorem three [Fintype I] (few : Fintype.card I ≤ 3) : f.Shared := by
  rw [shared_iff]
  obtain ⟨L,il,hl⟩ := pair_options f.left
  obtain ⟨R,ir,hr⟩ := pair_options f.right
  by_contra miss
  have bad (p : Bool × Bool) : ∃ i, ¬Joins (f.name i) (f.last i) (L p.1) (R p.2) := by
    by_contra! h
    exact miss ⟨_,_,hl p.1,hr p.2,h⟩
  choose stop no using bad
  have inj : Function.Injective stop := by
    intro p q eq
    have h := no q
    rw [← eq] at h
    obtain ⟨a,b⟩ := one_ban (f.nonzero (stop p)) (f.changes _)
      (by rw [f.begins]; exact hl p.1) (by rw [f.ends]; exact hr p.2)
      (by rw [f.begins]; exact hl q.1) (by rw [f.ends]; exact hr q.2)
      (no p) h
    exact Prod.ext (il a) (ir b)
  have := (Fintype.card_le_of_injective stop inj).trans few
  simp at this

end Bundle

/-- Two interior lists can be made to force the same colour. -/
def arm (x y : Ink) (i : ℕ) : Ink :=
  if i = 1 then blue + x else if i = 2 then blue + y else blue

theorem blocked (l : Legal blue s) (r : Legal blue t) : ¬Joins (arm s t) 3 s t := by
  rintro ⟨q,⟨ok,ne⟩,rfl,rfl⟩
  have forced : ∀ x y : Ink, Legal blue x → Legal (blue + x) y → x ≠ y → y = blue := by
    decide +kernel
  have h := forced _ _ l (ok 1 (by decide)) (ne 0 (by decide))
  have k := forced _ _ r (ok 2 (by decide)) (ne 2 (by decide)).symm
  exact ne 1 (by decide) (h.trans k.symm)

def pick (j : Bool) : Ink := if j then red else purple

def four : Bundle (Bool × Bool) where
  last := fun _ => 3
  name := fun j => arm (pick j.1) (pick j.2)
  left := blue
  right := blue
  left_ne := by decide
  right_ne := by decide
  begins := fun _ => rfl
  ends := fun _ => rfl
  nonzero := by
    intro p j _
    unfold arm
    split_ifs
    · revert p; decide +kernel
    · revert p; decide +kernel
    decide
  changes := by
    intro p h
    have n : ∀ j : Bool, blue + pick j ≠ blue := by decide +kernel
    exact n p.1 (h 1 (by decide))

theorem sharp : ¬four.Shared := by
  rw [Bundle.shared_iff]
  rintro ⟨x,y,(l : Legal blue x),(r : Legal blue y),h⟩
  have covers : ∀ v, Legal blue v → ∃ j, pick j = v := by decide +kernel
  obtain ⟨i,rfl⟩ := covers _ l
  obtain ⟨j,rfl⟩ := covers _ r
  exact blocked l r (h (i,j))

end FourColor.Augment.Local.Port.Ring.Wire
