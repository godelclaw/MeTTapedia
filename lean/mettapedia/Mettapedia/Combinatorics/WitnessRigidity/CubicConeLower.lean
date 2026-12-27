import Mettapedia.Combinatorics.WitnessRigidity.CubicConeProbe

/-!
# A fourfold lower bound for products of constrained factors
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CubicCone
open Finset CubicTest Module
open scoped Classical

variable {I V : Type*} [AddCommGroup V] [Module ℚ V]
variable {s : V} {x : I → V} {h g : Dual ℚ V} {i j : I}

variable [Fintype I] {y z u : I → V} {w : I → ℚ} {a b c d : Cone V}

/-- A tensor identity tested against products of linear forms. -/
def Represents (a b c d : Cone V) (x y z u : I → V) (w : I → ℚ) : Prop :=
  ∀ p q r t : Dual ℚ V,
    ∑ i, w i * (p (x i) * q (y i) * r (z i) * t (u i)) =
      p a.target * q b.target * r c.target * t d.target

theorem lower (ax : ∀ i, a.allowed (x i)) (by' : ∀ i, b.allowed (y i))
    (cz : ∀ i, c.allowed (z i)) (du : ∀ i, d.allowed (u i))
    (e : Represents a b c d x y z u w) : 9 ≤ Fintype.card I := by
  obtain ⟨A,α,ha⟩ := a.realize ax
  obtain ⟨B,β,hb⟩ := b.realize by'
  obtain ⟨C,γ,hc⟩ := c.realize cz
  obtain ⟨D,δ,hd⟩ := d.realize du
  rw [← card_univ]
  apply CubicTest.four (a := A) (b := B) (c := C) (d := D)
  refine ⟨fun i => w i * (α i * β i * γ i * δ i),?_⟩
  rintro _ ⟨f,_,hf,⟨g,_,hg,⟨k,_,hk,⟨l,_,hl,rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩
  obtain ⟨p,hp,pa⟩ := ha f hf
  obtain ⟨q,hq,qb⟩ := hb g hg
  obtain ⟨r,hr,rc⟩ := hc k hk
  obtain ⟨t,ht,td⟩ := hd l hl
  have eq := e p q r t
  rw [hp,hq,hr,ht,one_mul,one_mul,one_mul] at eq
  rw [← eq]
  apply sum_congr rfl
  intro i _
  rw [← pa,← qb,← rc,← td]
  simp only [Pi.mul_apply,mul_one]
  ring

noncomputable def live (x y z u : I → V) (w : I → ℚ) : Finset I :=
  univ.filter fun i => x i ≠ 0 ∧ y i ≠ 0 ∧ z i ≠ 0 ∧ u i ≠ 0 ∧ w i ≠ 0

/-- Zero factors and zero weights can be discarded before normalization. -/
theorem live_lower (ax : ∀ i, x i ≠ 0 → a.allowed (x i))
    (by' : ∀ i, y i ≠ 0 → b.allowed (y i)) (cz : ∀ i, z i ≠ 0 → c.allowed (z i))
    (du : ∀ i, u i ≠ 0 → d.allowed (u i)) (e : Represents a b c d x y z u w) :
    9 ≤ (live x y z u w).card := by
  let v := live x y z u w
  have ok (i : v) := (mem_filter.mp i.property).2
  rw [← Fintype.card_coe]
  apply lower (w := fun i : v => w i)
    (fun i : v => ax i (ok i).1) (fun i : v => by' i (ok i).2.1)
    (fun i : v => cz i (ok i).2.2.1) (fun i : v => du i (ok i).2.2.2.1)
  intro p q r t
  rw [← e p q r t]
  refine Eq.trans (sum_attach v (fun i => w i * (p (x i) * q (y i) * r (z i) * t (u i)))) ?_
  apply sum_subset (subset_univ v)
  intro i _ out
  by_cases a₀ : x i = 0
  · simp [a₀]
  by_cases b₀ : y i = 0
  · simp [b₀]
  by_cases c₀ : z i = 0
  · simp [c₀]
  by_cases d₀ : u i = 0
  · simp [d₀]
  have zero : w i = 0 := by_contra fun h => out
    (mem_filter.mpr ⟨mem_univ i,a₀,b₀,c₀,d₀,h⟩)
  simp [zero]

end Mettapedia.Combinatorics.WitnessRigidity.CubicCone
