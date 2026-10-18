import Mettapedia.GraphTheory.FourColor.FullereneL0ColourContract

/-! # A literal cubic path with its end and side ports

Every path vertex has one side port. Its two end incidences are retained
separately, including for a one-vertex path. A sequence of edge colours and
one side colour per vertex reconstruct a complete proper tangle colouring
exactly when their consecutive triples are proper.
-/

namespace Mettapedia.GraphTheory.FourColor.CubicPathTangle

open GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle
open scoped Matrix

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

abbrev Interior (n : Nat) := Fin n × Bool
abbrev Ports (n : Nat) := Fin 2 ⊕ Fin (n+1)
abbrev D (n : Nat) := Interior n ⊕ Ports n

def slot (n : Nat) : D n → Fin (n+1) × Fin 3
  | .inl (e,false) => (e.castSucc,2)
  | .inl (e,true) => (e.succ,0)
  | .inr (.inl p) => ![(0,0),(Fin.last n,2)] p
  | .inr (.inr v) => (v,1)

def star (n : Nat) (d : Fin (n+1) × Fin 3) : D n :=
  if d.2 = 0 then
    if h : d.1 = 0 then .inr (.inl 0)
    else .inl (⟨d.1.val-1,by have := d.1.isLt; have := Fin.val_ne_of_ne h; omega⟩,true)
  else if d.2 = 1 then .inr (.inr d.1)
  else
    if h : d.1 = Fin.last n then .inr (.inl 1)
    else .inl (⟨d.1.val,by have := d.1.isLt; have := Fin.val_ne_of_ne h; simp at this; omega⟩,false)

def coordinates (n : Nat) : D n ≃ Fin (n+1) × Fin 3 where
  toFun := slot n
  invFun := star n
  left_inv := by
    rintro (⟨e,b⟩ | (p | v))
    · cases b <;> simp [star,slot,Fin.ext_iff]
      omega
    · fin_cases p <;> simp [star,slot]
    · simp [star,slot]
  right_inv := by
    rintro ⟨v,s⟩
    fin_cases s
    · by_cases h : v=0
      · subst v; simp [star,slot]
      · simp [star,slot,h,Fin.ext_iff]
        have := Fin.val_ne_of_ne h
        simp only [Fin.val_zero] at this
        omega
    · simp [star,slot]
    · by_cases h : v=Fin.last n
      · subst v; simp [star,slot]
      · simp [star,slot,h,Fin.ext_iff]

def piece (n : Nat) : PortTangle (Fin (n+1)) (Interior n) (Ports n) where
  vert d := (slot n d).1
  alpha := fun (e,b) => (e,!b)
  alpha_involutive := by rintro ⟨e,b⟩;cases b <;> rfl
  alpha_fixfree := by rintro ⟨e,b⟩;cases b <;> simp
  no_self_loops := by
    rintro ⟨e,b⟩
    cases b <;> simp [slot,Fin.ext_iff]

def read (n : Nat) (line : Nat → Color) (legs : Fin (n+1) → Color) : D n → Color
  | .inl (e,_) => line (e.val+1)
  | .inr (.inl p) => ![line 0,line (n+1)] p
  | .inr (.inr v) => legs v

def field (n : Nat) (line : Nat → Color) (legs : Fin (n+1) → Color) : Coloring (piece n) where
  color := read n line legs
  invariant := fun _ => rfl

theorem star_read (n : Nat) (line : Nat → Color) (legs : Fin (n+1) → Color)
    (v : Fin (n+1)) (s : Fin 3) :
    read n line legs (star n (v,s)) = ![line v.val,legs v,line (v.val+1)] s := by
  fin_cases s
  · by_cases h : v=0
    · subst v; simp [star,read]
    · have positive : 1 ≤ v.val := by
        have := Fin.val_ne_of_ne h
        simp only [Fin.val_zero] at this
        omega
      simp [star,read,h,Nat.sub_add_cancel positive]
  · simp [star,read]
  · by_cases h : v=Fin.last n
    · subst v; simp [star,read]
    · simp [star,read,h]

def Extension (n : Nat) (line : Nat → Color) (legs : Fin (n+1) → Color) : Prop :=
  ∀ v, ProperColorTriple (line v.val) (legs v) (line (v.val+1))

theorem field_proper_iff (n : Nat) (line : Nat → Color) (legs : Fin (n+1) → Color) :
    IsProper (field n line legs) ↔ Extension n line legs := by
  rw [FullereneL0ColourContract.proper_iff_vertex_triples (piece n) (coordinates n)
    (fun _ => rfl)]
  change (∀ v, ProperColorTriple (read n line legs (star n (v,0)))
    (read n line legs (star n (v,1))) (read n line legs (star n (v,2)))) ↔ _
  simp only [star_read,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  rfl

theorem boundary_word (n : Nat) (line : Nat → Color) (legs : Fin (n+1) → Color) :
    word (field n line legs) = Sum.elim ![line 0,line (n+1)] legs := by
  funext p
  rcases p with p | v
  · fin_cases p <;> rfl
  · rfl

end Mettapedia.GraphTheory.FourColor.CubicPathTangle
