import Mettapedia.Combinatorics.WitnessRigidity.CubicConeTests

/-!
# A single common affine chart suffices for a finite family
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CubicCone
open Finset CubicTest Module
open scoped Classical

universe u v
variable {I : Type u} {V : Type v} [AddCommGroup V] [Module ℚ V]
variable {s : V} {x : I → V} {h g : Dual ℚ V} {i j : I}

def probe (a : Cone V) (ok : ∀ i, a.allowed (x i)) (zero : g a.target = 0)
    (hx : ∀ i, g (x i) = 1) : CubicTest.Probe.{u,v} I where
  Tag := V
  tag i := offset a.target a.height (x i)
  height i := a.height (x i)
  test := test a.target x
  shift := shift a.norm zero hx
  flat f hf i j eq := by
    obtain ⟨l,hl,e⟩ := hf
    rw [e,e]
    exact offset_flat hl eq
  separate _ _ := separate a.norm zero hx
  cap := cap a ok

/-- All tests of the probe come from evaluating the same original letters,
with a rescaling per letter that is independent of the test. -/
theorem Cone.realize [Finite I] (a : Cone V) (ok : ∀ i, a.allowed (x i)) :
    ∃ (p : CubicTest.Probe.{u,v} I) (r : I → ℚ), ∀ f, p.test f →
      ∃ l : Dual ℚ V, l a.target = 1 ∧ ∀ i, r i * f i = l (x i) := by
  obtain ⟨m,zero,nz⟩ := normalize (x := x) a.norm (fun i => a.off _ (ok i))
  let y (i) := (m (x i))⁻¹ • x i
  have good (i) : a.allowed (y i) := a.scale _ (ok i) _ (inv_ne_zero (nz i))
  have unit (i) : m (y i) = 1 := by
    unfold y
    rw [map_smul,smul_eq_mul,inv_mul_cancel₀ (nz i)]
  refine ⟨probe a good zero unit,fun i => m (x i),?_⟩
  intro f hf
  obtain ⟨l,one,val⟩ := hf
  refine ⟨l,one,fun i => ?_⟩
  rw [val]
  simp only [y,map_smul,smul_eq_mul,← mul_assoc,mul_inv_cancel₀ (nz i),one_mul]

end Mettapedia.Combinatorics.WitnessRigidity.CubicCone
