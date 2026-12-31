import MettapediaFourColor.LocalDoorGraph
import MettapediaFourColor.LocalVertexKempe

/-!
# Operational separation on a simple graph

The starting point is an arbitrary actual proper assignment with equal
endpoints, in the same four-element palette used by the local geometry.
For the negative result a step is an ordinary single connected-component
swap. For the upper bound we give all intermediate assignments and
measure simultaneous rounds. The terminal assignment extends across the
missing edge.
-/
namespace FourColor.Augment.Local.Port.Door
open SimpleGraph
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Node
open Dual.Moment
variable {A B V : Type} {D : Panel A} {E : Panel B} {d : Network D} {e : Network E}
variable {p q : Node A B → Ink}

noncomputable def number : Ink ≃ C := Fintype.equivFinOfCardEq (by decide)

def fieldOf (p : Node A B → Ink) := read (number ∘ p)

theorem read_iff (r : Realised d e) :
    Vertex.Proper (graph d e) p ↔ Valid D E (fieldOf p) := by
  rw [fieldOf,← legal_iff r]
  simp only [Vertex.Proper,Legal,Function.comp_apply,ne_eq,number.injective.eq_iff]

noncomputable def translate (a : Ink) : Perm where
  toFun x := number (number.symm x + a)
  invFun x := number (number.symm x + a)
  left_inv x := by
    simp only [Equiv.symm_apply_apply]
    rw [show ∀ x a : Ink, x + a + a = x by decide,Equiv.apply_symm_apply]
  right_inv x := by
    simp only [Equiv.symm_apply_apply]
    rw [show ∀ x a : Ink, x + a + a = x by decide,Equiv.apply_symm_apply]

theorem lift_step (r : Realised d e) (h : Vertex.Proper (graph d e) p)
    (step : Vertex.Step (graph d e) p q) : Involution D E (fieldOf p) (fieldOf q) := by
  obtain ⟨a,_,s,rfl⟩ := step
  let q := Vertex.flip (graph d e) p a s
  have move (i : Node A B) : number (q i) = number (p i) ∨
      number (q i) = translate a (number (p i)) := by
    dsimp [q,Vertex.flip]
    split
    · right
      simp [translate]
    left
    rfl
  exact ⟨(read_iff r).mp h,(read_iff r).mp (Vertex.flip_proper h),translate a,
    (translate a).left_inv,fun i => move (axis i),fun i => move (up i),fun i => move (down i)⟩

theorem locked (cd : Cap D) (ce : Cap E) (r : Realised d e) (h : Vertex.Proper (graph d e) p)
    (a : p (axis 0) = p (axis 1)) (steps : Vertex.Route (graph d e) p q) :
    q (axis 0) = q (axis 1) := by
  induction steps with
  | refl => exact a
  | tail g step ih =>
    exact number.injective (hold cd ce (lift_step r (Vertex.route_proper h g) step)
      (congrArg number ih))

inductive Rounds (H : SimpleGraph V) (x y : V) : ℕ → (V → Ink) → Prop
  | finish {k p} : Vertex.Proper H p → p x ≠ p y → Rounds H x y k p
  | move {k p q} (σ : Equiv.Perm Ink) : Vertex.Proper H p → Push.Mix p (σ ∘ p) q →
      Rounds H x y k q → Rounds H x y (k+1) p

def Field.ink (w : Field A B) := number.symm ∘ w.all

@[simp] theorem Field.encode (w : Field A B) : fieldOf w.ink = w := by
  simp [fieldOf,ink,Function.comp_def]

theorem Escape.run {w : Field A B} {k : ℕ} (a : Escape D E k w) (r : Realised d e) :
    Rounds (graph d e) (axis 0) (axis 1) k w.ink := by
  have good {u : Field A B} (v : Valid D E u) : Vertex.Proper (graph d e) u.ink :=
    (read_iff r).mpr (by simpa)
  induction a with
  | stop v h => exact .finish (good v) (fun c => h (number.symm.injective c))
  | @step n w z σ v m _ ih =>
    refine .move (q := z.ink) ((number.trans σ).trans number.symm) (good v) ?_ ih
    intro i
    have ch : z.all i = w.all i ∨ z.all i = σ (w.all i) := by
      cases i with
      | axis j => exact m.1 j
      | up j => exact m.2.1 j
      | down j => exact m.2.2 j
    simpa only [Field.ink,Function.comp_apply,Equiv.trans_apply,Equiv.apply_symm_apply,
      number.symm.injective.eq_iff] using ch

theorem unlock (cd : Cap D) (ce : Cap E) (r : Realised d e) (h : Vertex.Proper (graph d e) p) :
    Rounds (graph d e) (axis 0) (axis 1) 5 p := by
  have eq : (fieldOf p).ink = p := by simp [fieldOf,Field.ink,Function.comp_def]
  exact eq ▸ (escape cd.toMobile ce.toMobile ((read_iff r).mp h)).run r

end

end FourColor.Augment.Local.Port.Door
