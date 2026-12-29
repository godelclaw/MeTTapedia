import MettapediaFourColor.LocalPortFreezeLower

/-!
# Alternation locks a whole sleeve to one of two behaviours
-/
namespace FourColor.Augment.Local.Port.Vertex.Freeze
open SimpleGraph Relation Equiv Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Circle
variable {I : Type} [Fintype I] [DecidableEq I] {c : Circle I} {h : ℕ}
open Node
local notation "V" => Node c h

def Allowed (s t : Bool) (x : Ink) :=
  x = shade s t false false ∨ x = shade s t true false

def Uses (p : V → Ink) (s : Bool) (j : Fin (h + 1)) :=
  ∀ v, Allowed s (parity j.val) (p (ring s j v))

def Kept (p : V → Ink) := ∀ s j, Uses p s j

theorem two_left : ∀ s t : Bool, ∀ x y z : Ink, x ≠ y → x ≠ z → y ≠ z →
    Allowed s t y → Allowed s t z → Allowed s (!t) x := by
  have free : ∀ s t : Bool, ∀ x : Ink, x ≠ shade s t false false →
      x ≠ shade s t true false → Allowed s (!t) x := by
    unfold Allowed
    decide +kernel
  rintro s t x y z xy xz yz (rfl|rfl) (rfl|rfl)
  · exact (yz rfl).elim
  · exact free s t x xy xz
  · exact free s t x xz xy
  exact (yz rfl).elim

theorem only_other : ∀ s t b : Bool, ∀ x : Ink, Allowed s t x →
    shade s t b false ≠ x → x = shade s t (!b) false := by
  unfold Allowed
  decide +kernel

variable {H : SimpleGraph (Node c h)} {s : Bool} {p q : Node c h → Ink}
  {j k : Fin (h + 1)}

omit [Fintype I] [DecidableEq I] in
theorem neighbours (t : c.Retains h H s) (d : successive j k) (v : I × Bool) :
    ∃ u, H.Adj (ring s j v) (ring s k v) ∧ H.Adj (ring s j v) (ring s k u) ∧
      H.Adj (ring s k v) (ring s k u) := by
  rcases d with ⟨i,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact ⟨_,t.straight i v,t.across i v,t.row _ _⟩
  refine ⟨(c.roll s).symm v,(t.straight i v).symm,?_,?_⟩
  · simpa only [Equiv.apply_symm_apply] using (t.across i ((c.roll s).symm v)).symm
  simpa only [Equiv.apply_symm_apply] using (t.row i.castSucc ((c.roll s).symm v)).symm

omit [Fintype I] [DecidableEq I] in
theorem inherit_row (t : c.Retains h H s) (ok : Proper H p)
    (d : successive j k) (f : Uses p s j) : Uses p s k := by
  intro v
  obtain ⟨u,e,g,r⟩ := neighbours t (j := k) (k := j)
    (by obtain ⟨i,a⟩ := d; exact ⟨i,a.symm⟩) v
  rw [across_row d]
  exact two_left _ _ _ _ _ (ok e) (ok g) (ok r) (f v) (f u)

omit [Fintype I] [DecidableEq I] in
theorem sleeve (t : c.Retains h H s) (ok : Proper H p)
    (f : Uses p s j) (l : Fin (h + 1)) : Uses p s l := by
  induction by_levels j l with
  | refl => exact f
  | tail _ d ih => exact inherit_row t ok d ih

omit [Fintype I] [DecidableEq I] in
theorem ordered [Finite I] (t : c.Retains h H s) (ok : Proper H p)
    (f : Uses p s j) {v : I × Bool}
    (e : c.initial.paint h (ring s j v) = p (ring s j v)) :
    ∀ u, c.initial.paint h (ring s j u) = p (ring s j u) := by
  intro u
  induction advance (c.one s v u) with
  | refl => exact e
  | @tail a b _ step ih =>
    change c.roll s a = b at step
    subst b
    rw [along_next]
    exact (only_other _ _ a.2 _ (f _) (by
      rw [← stripe,ih]
      exact ok (t.row j a))).symm

/-- A move is allowed to change every site except for one row of
its own choice on each side. The two rows need not be at the same level. -/
def Miss (H : SimpleGraph (Node c h)) (p q : Node c h → Ink) :=
  Proper H q ∧ ∀ s, ∃ j, ∀ v, p (ring s j v) = q (ring s j v)

omit [Fintype I] [DecidableEq I] in
theorem invariant (t : ∀ s, c.Retains h H s) (init : Kept p)
    (r : ReflTransGen (Miss H) p q) : Kept q := by
  induction r with
  | refl => exact init
  | tail _ move ih =>
    intro s j
    obtain ⟨k,e⟩ := move.2 s
    apply sleeve (t s) move.1 (j := k) _ j
    intro v
    rw [← e v]
    exact ih s k v

omit [Fintype I] [DecidableEq I] in
theorem initially (c : Circle I) (h : ℕ) : Kept (c.initial.paint h) := by
  rintro s j ⟨i,_|_⟩
  · exact .inl rfl
  exact .inr rfl

end Circle

end
end FourColor.Augment.Local.Port.Vertex.Freeze
