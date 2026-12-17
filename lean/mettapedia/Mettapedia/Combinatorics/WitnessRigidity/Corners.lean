import Mettapedia.Combinatorics.WitnessRigidity.Spin

/-!
# Affine holes and Boolean corners over the ternary field

A hole is a rejected Boolean point in the affine hull. A corner is
a hole witnessed by the three other vertices of a rectangle. Stability
asks for a corner that survives all the same Boolean affine readings as
a given hole. Such readings are affine functions with nonzero values,
using the sign convention for bits.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Corner

open Spin

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {P Q : Finset ι → Prop}
  {x y a b c u v w z : Finset ι} {L : Finset ι → F} {m d : ℕ}

def Hull (P : Finset ι → Prop) (x : Finset ι) :=
  ∀ L : Finset ι → F, LinearForm L → (∀ y, P y → L y = 0) → L x = 0

def Closed (P : Finset ι → Prop) := ∀ x, Hull P x → P x

def Rectangle (a b c y : Finset ι) :=
  ∀ i, spin i y = spin i a + spin i b - spin i c

def AtPoint (P : Finset ι → Prop) (y : Finset ι) :=
  ¬ P y ∧ ∃ a b c, P a ∧ P b ∧ P c ∧ Rectangle a b c y

def Survives (P : Finset ι → Prop) (x y : Finset ι) :=
  ∀ L : Finset ι → F, LinearForm L → (∀ z, P z → L z ≠ 0) → L x ≠ 0 → L y ≠ 0

def Stable (P : Finset ι → Prop) :=
  ∀ x, Hull P x → ¬ P x → ∃ y, AtPoint P y ∧ Survives P x y

theorem affine_signs (h : LinearForm L) :
    ∃ (e : F) (t : ι → F), ∀ x, L x = e + linear t x := by
  obtain ⟨e,t,g⟩ := h
  refine ⟨e - ∑ i, t i,t,fun x => ?_⟩
  rw [g,linear_formula]
  ring

theorem Rectangle.apply (r : Rectangle a b c y) (h : LinearForm L) :
    L y = L a + L b - L c := by
  obtain ⟨e,t,g⟩ := affine_signs h
  simp only [g,linear,r _,sub_mul,add_mul,sum_add_distrib,sum_sub_distrib]
  ring

theorem four_apply (r : ∀ i, spin i x = spin i a + spin i b + spin i c + spin i y)
    (h : LinearForm L) : L x = L a + L b + L c + L y := by
  obtain ⟨e,t,g⟩ := affine_signs h
  have he : e = e+e+e+e := (show ∀ z : F, z = z+z+z+z by decide) e
  simp only [g,linear,r _,add_mul,sum_add_distrib]
  linear_combination he

omit [Fintype ι] [DecidableEq ι] in
theorem Closed.of_rows (h : Rows P m) : Closed P := by
  obtain ⟨E,hE,eq⟩ := h
  exact fun x hx => (eq x).mpr fun i => hx _ (hE i) (fun y hy => (eq y).mp hy i)

omit [Fintype ι] [DecidableEq ι] in
theorem Survives.refl : Survives P x x := fun _ _ _ a => a

theorem AtPoint.hull (h : AtPoint P y) : Hull P y := by
  obtain ⟨_,a,b,c,ha,hb,hc,e⟩ := h
  intro L hL z
  rw [e.apply hL,z _ ha,z _ hb,z _ hc,add_zero,sub_zero]

omit [Fintype ι] in
theorem Stable.of_closed (h : Closed P) : Stable P := fun x hx b => (b (h x hx)).elim

theorem Stable.closed_iff (h : Stable P) : Closed P ↔ ∀ y, ¬ AtPoint P y := by
  refine ⟨fun g y p => p.1 (g _ p.hull),?_⟩
  intro g x hx
  by_contra b
  obtain ⟨y,hy,_⟩ := h x hx b
  exact g y hy

/-- Two rectangles can force a third point, even when it is not itself
an omitted corner. The fourth term in the sum keeps the coefficients
affine in characteristic three. -/
theorem Survives.two (ha : P a) (hb : P b) (hc : P c)
    (hu : P u) (hv : P v) (hw : P w)
    (r : Rectangle a b c y) (s : Rectangle u v w y)
    (e : ∀ i, spin i x = spin i a + spin i c + spin i u + spin i w) :
    Survives P x y := by
  intro L hL good live dead
  have rule : ∀ p q t : F, p ≠ 0 → q ≠ 0 → t ≠ 0 → 0 = p+q-t → p+t = 0 := by decide
  have ab := rule _ _ _ (good _ ha) (good _ hb) (good _ hc)
    (dead.symm.trans (r.apply hL))
  have uv := rule _ _ _ (good _ hu) (good _ hv) (good _ hw)
    (dead.symm.trans (s.apply hL))
  apply live
  rw [four_apply e hL,add_assoc _ (L u),ab,uv,add_zero]

end Corner

end Mettapedia.Combinatorics.WitnessRigidity
