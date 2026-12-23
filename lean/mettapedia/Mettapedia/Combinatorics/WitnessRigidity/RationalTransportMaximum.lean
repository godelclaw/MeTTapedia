import Mettapedia.Combinatorics.WitnessRigidity.RationalTransportUniversal

/-!
# A finite least test suite and attainment without any continuity assumption
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.RationalTransport
open Finset
open scoped Classical
open JointTest TreeTransport UniformTransport

variable {X Y I : Type*} [Fintype X] [Fintype Y] [Fintype I]
def Suite (I X Y : Type*) [Fintype X] [Fintype Y] :=
  {z : (X → ℝ) × (Y → ℝ) // Law z.1 ∧ Law z.2 ∧ Pinned I z.1 z.2}

theorem finite_suite (I X Y : Type*) [Fintype X] [Fintype Y] [Fintype I] :
    Finite (Suite I X Y) := by
  let f (z : Suite I X Y) := z.property.2.2.choose
  have hf : Function.Injective f := by
    intro x y he
    have hx := x.property.2.2.choose_spec.1
    change AgreesOn (f x) x.val.1 x.val.2 at hx
    rw [he] at hx
    have hh := y.property.2.2.choose_spec.2 _ _ x.property.1 x.property.2.1 hx
    exact Subtype.ext (Prod.ext hh.1 hh.2)
  exact Finite.of_injective f hf

variable [Nonempty I] [Nonempty X] [Nonempty Y]

theorem maximum (c : X → Y → ℝ) (d : I → X → Y → ℝ) :
    ∃ r s, Law r ∧ Law s ∧ Pinned I r s ∧ Empirical (ceiling I (X ⊕ Y)) r s ∧
      ∀ p q, Law p → Law q → gain c d p q ≤ gain c d r s := by
  let _ := finite_suite I X Y
  let _ := Fintype.ofFinite (Suite I X Y)
  obtain ⟨r,s,hr,hs,_,_,hk,_⟩ := improve
    (uniform_law (univ_nonempty (α := X))) (uniform_law (univ_nonempty (α := Y))) c d
  let a : Suite I X Y := ⟨(r,s),hr,hs,hk⟩
  let g (z : Suite I X Y) := gain c d z.val.1 z.val.2
  obtain ⟨z,_,hz⟩ := exists_max_image univ g ⟨a,mem_univ _⟩
  obtain ⟨h₁,h₂,h₃⟩ := z.property
  refine ⟨_,_,h₁,h₂,h₃,pinned_size h₁ h₂ h₃,?_⟩
  intro p q hp hq
  obtain ⟨x,y,hx,hy,_,_,he,_,hl⟩ := improve hp hq c d
  exact hl.trans (hz ⟨(x,y),hx,hy,he⟩ (mem_univ _))

end Mettapedia.Combinatorics.WitnessRigidity.RationalTransport
