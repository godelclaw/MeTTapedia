import MettapediaFourColor.TriangleHinge
import MettapediaFourColor.CylinderHeawood

/-!
# Simultaneous changes of horizontal diagonals

Rows 0 through k+1 have k internal rims. Site (t,i) is on rim t+1.
Each side of each band belongs to just one horizontal edge. Sites
can therefore share vertices, but never claim the same triangle.
-/
namespace FourColor.HingeCylinder

open CylinderDarts TriangleHinge
open Mettapedia.GraphTheory.FourColor GoertzelV24FaceDualConnectedness
noncomputable section
set_option backward.isDefEq.respectTransparency false

def paint (a b : ℕ) : Color :=
  if a % 2 = 0 then (if b % 2 = 0 then .c0 else .c1)
  else (if b % 2 = 0 then .c2 else .c3)

theorem paint_ne {a b d e : ℕ} (h : a % 2 ≠ d % 2 ∨ b % 2 ≠ e % 2) :
    paint a b ≠ paint d e := by
  unfold paint
  split_ifs <;> first | decide | omega

variable {k n : ℕ}

abbrev V (k n : ℕ) := Vertex k (Fin (n + 5))
abbrev D (k n : ℕ) := Dart k (Fin (n + 5))
abbrev Site (k n : ℕ) := Fin k × Fin (n + 5)
abbrev rot (n : ℕ) := FiniteAntiprism.cycle n

def colour : V k n → Color
  | .inl (r,i) => paint r.val i.val
  | .inr false => paint 1 0
  | .inr true => paint (k+2) 0

theorem alternate (even : (n + 5) % 2 = 0) (i : Fin (n + 5)) :
    (rot n i).val % 2 ≠ i.val % 2 := by
  rw [rot,FiniteAntiprism.cycle,finRotate_apply,Fin.val_add]
  have one : (1 : Fin (n + 5)).val = 1 := by simp
  rw [one]
  by_cases h : i.val + 1 = n + 5
  · rw [h,Nat.mod_self]
    omega
  · rw [Nat.mod_eq_of_lt (by omega : i.val + 1 < n + 5)]
    omega

theorem old (even : (n + 5) % 2 = 0) (d : D k n) :
    colour (source k (rot n) d) ≠ colour (source k (rot n) (CylinderDarts.flip k (rot n) d)) := by
  rw [reverse_source_target]
  rcases d with ⟨⟨kind,p⟩,i⟩
  have alt := alternate even i
  rcases kind with cap | ⟨side,r⟩
  · cases cap <;> fin_cases p <;> apply paint_ne <;>
      (try simp only [Fin.val_zero,Fin.val_last]) <;> omega
  · cases side <;> fin_cases p <;>
      apply paint_ne <;> (try simp only [upper,lower,Fin.val_castSucc,Fin.val_succ]) <;> omega

/-- Two orientations of the old edge. -/
def slot (s : Site k n) : Bool → D k n
  | false => ((.inr (false,s.1.succ),0),s.2)
  | true => ((.inr (true,s.1.castSucc),1),s.2)

def tip (s : Site k n) : Bool → V k n
  | false => .inl (s.1.castSucc.castSucc,rot n s.2)
  | true => .inl (s.1.succ.succ,s.2)

theorem unique {s t : Site k n} {a b : Bool} (h : slot s a = slot t b) :
    s = t ∧ a = b := by
  rcases s with ⟨u,i⟩
  rcases t with ⟨v,j⟩
  cases a <;> cases b <;> simp_all [slot,Fin.ext_iff]

theorem reverse (s : Site k n) (b : Bool) :
    CylinderDarts.flip k (rot n) (slot s b) = slot s (!b) := by
  rcases s with ⟨t,i⟩
  have h : t.val ≠ k := Nat.ne_of_lt t.isLt
  cases b <;> simp [slot,CylinderDarts.flip,h,previous,next,Fin.ext_iff]

/-- These are the third vertices of the two incident native faces. -/
theorem corner (s : Site k n) (b : Bool) :
    source k (rot n) (face k (face k (slot s b))) = tip s (!b) := by
  cases b <;> rfl

theorem ready (even : (n + 5) % 2 = 0) (s : Site k n) :
    let x := colour (tip s false)
    let y := colour (tip s true)
    let z := colour (source k (rot n) (slot s true))
    let w := colour (source k (rot n) (slot s false))
    legal x z y w ∧ crosses x z y w ∧ turn z w x = turn w z y ∧ legal z y w x := by
  intro x y z w
  have alt := alternate even s.2
  have h : legal x z y w := by
    simp only [legal,x,y,z,w,colour,tip,slot,source,upper,lower,Fin.val_castSucc,Fin.val_succ]
    refine ⟨?_,?_,?_,?_,?_⟩ <;> apply paint_ne <;> omega
  have d : x ≠ y := paint_ne (.inr alt)
  obtain ⟨a,_,_,b⟩ := switch_iff h
  exact ⟨h,(switch_iff h).2.1.mp d,b.mp d,a.mpr d⟩

/-- Only the two darts of a selected edge acquire new origins. -/
def changed (pick : Site k n → Prop) (d : D k n) (s : Site k n × Bool) :=
  pick s.1 ∧ slot s.1 s.2 = d

open Classical in
def origin (pick : Site k n → Prop) (d : D k n) : V k n :=
  if h : ∃ a, changed pick d a then tip h.choose.1 h.choose.2 else source k (rot n) d

variable (pick : Site k n → Prop)

theorem moved (s : Site k n) (b : Bool) (hs : pick s) :
    origin pick (slot s b) = tip s b := by
  have h : ∃ a, changed pick (slot s b) a := ⟨(s,b),hs,rfl⟩
  rw [origin,dite_eq_left h]
  obtain ⟨p,q⟩ := unique h.choose_spec.2
  rw [p,q]

theorem fixed {d : D k n} (h : ¬∃ a, changed pick d a) :
    origin pick d = source k (rot n) d ∧
    origin pick (CylinderDarts.flip k (rot n) d) =
      source k (rot n) (CylinderDarts.flip k (rot n) d) := by
  refine ⟨dite_eq_right h,dite_eq_right ?_⟩
  rintro ⟨⟨s,b⟩,hs,eq⟩
  apply h
  refine ⟨(s,!b),hs,?_⟩
  change slot s b = _ at eq
  change slot s (!b) = _
  rw [← reverse,eq,CylinderDarts.flip_flip]

theorem simultaneous (even : (n + 5) % 2 = 0) (d : D k n) :
    colour (origin pick d) ≠ colour (origin pick (CylinderDarts.flip k (rot n) d)) := by
  by_cases h : ∃ a, changed pick d a
  · obtain ⟨⟨s,b⟩,hs,rfl⟩ := h
    change colour (origin pick (slot s b)) ≠
      colour (origin pick (CylinderDarts.flip _ _ (slot s b)))
    rw [reverse,moved pick s _ hs,moved pick s _ hs]
    have ne := (ready even s).2.2.2.2.2.2.2
    cases b
    · exact ne.symm
    · exact ne
  · rw [(fixed pick h).1,(fixed pick h).2]
    exact old even d

/-- Recognition by an actual dart labelling transports the complete witness. -/
theorem transport {A E : Type*} [Fintype A] [DecidableEq A] [Fintype E] [DecidableEq E]
    (even : (n + 5) % 2 = 0) (R : RotationSystem A E) (v : A ≃ V k n) (d : R.D ≃ D k n)
    (src : ∀ a, v (R.vertOf a) = origin pick (d a))
    (rev : ∀ a, d (R.alpha a) = CylinderDarts.flip k (rot n) (d a)) :
    Nonempty ((rotationPrimalGraph R).Coloring Color) := by
  refine ⟨.mk (colour ∘ v) ?_⟩
  rintro _ _ ⟨a,rfl,rfl⟩
  simp only [Function.comp_apply,src,rev]
  exact simultaneous pick even _

end
end FourColor.HingeCylinder
