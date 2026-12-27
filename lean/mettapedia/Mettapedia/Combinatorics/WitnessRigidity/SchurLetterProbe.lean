import Mettapedia.Combinatorics.WitnessRigidity.SchurLetterCubic
import Mettapedia.Combinatorics.WitnessRigidity.CubicTestFour

/-!
# Each code with a cubic spike supplies the four-slot test interface
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SchurCode
open Finset Submodule Module
open scoped Classical
noncomputable section

variable {I : Type*} {A B C D E H S T U : Code I} {x y z f g w v l r : I → ℚ}
variable {s t u : Finset I} {i j k o : I}
variable [Fintype I]

/-- The extra site is assigned an ordinary direction. It never occurs in a test sum. -/
def ordinaryAt (o k i : I) := if i = o then k else i

omit [Fintype I] in
theorem ordinaryAt_ne (hk : k ≠ o) (i : I) : ordinaryAt o k i ≠ o := by
  by_cases h : i = o <;> simp [ordinaryAt,h,hk]

omit [Fintype I] in
theorem ordinaryAt_eq (hi : i ≠ o) (k : I) : ordinaryAt o k i = i := by
  simp [ordinaryAt,hi]

def Chart.probe (a : Chart A o v) (hk : k ≠ o) : CubicTest.Probe I where
  Tag := ↥A → ℚ
  tag i := tag A o v (ordinaryAt o k i)
  height i := (v (ordinaryAt o k i))⁻¹
  test f := ∃ x ∈ A, x o = 1 ∧ ∀ i, x (ordinaryAt o k i) / v (ordinaryAt o k i) = f i
  shift r := by
    obtain ⟨x,hx,one,h⟩ := a.shift r
    exact ⟨x,hx,one,fun i => h _ (ordinaryAt_ne hk i)⟩
  flat f hf i j eq := by
    obtain ⟨x,hx,one,h⟩ := hf
    rw [← h i,← h j,tag_value v o _ hx,tag_value v o _ hx,one,eq]
    ring
  separate i j neq := by
    obtain ⟨x,hx,one⟩ := (a.cross (ordinaryAt_ne hk i) (ordinaryAt_ne hk j) neq).unit
    obtain ⟨m,z⟩ := mem_cut.mp hx
    refine ⟨fun i => x (ordinaryAt o k i) / v (ordinaryAt o k i),⟨x,m,one,fun _ => rfl⟩,?_,?_⟩
    · dsimp only; rw [z _ (by simp),zero_div]
    dsimp only; rw [z _ (by simp),zero_div]
  cap s flat := by
    let q := ordinaryAt o k
    have sub : s.image q ⊆ Ordinary o := by
      intro i hi
      obtain ⟨j,_,rfl⟩ := mem_image.mp hi
      exact ordinary_iff.mpr (ordinaryAt_ne hk j)
    have h : ∀ i ∈ s.image q, ∀ j ∈ s.image q, tag A o v i = tag A o v j := by
      intro i hi j hj
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
      exact flat _ hx _ hy
    simpa only [image_image,Function.comp_def,q] using a.cap sub h

theorem Chart.test (a : Chart A o v) (hk : k ≠ o) (h : (a.probe hk).test f) :
    ∃ x ∈ A, x o = 1 ∧ ∀ i ∈ Ordinary o, x i = v i * f i := by
  obtain ⟨x,hx,one,eq⟩ := h
  refine ⟨x,hx,one,?_⟩
  intro i hi
  have n := ordinary_iff.mp hi
  rw [← eq,ordinaryAt_eq n,mul_div_cancel₀ _ (a.ne _ n)]

end

end Mettapedia.Combinatorics.WitnessRigidity.SchurCode
