import Mettapedia.Combinatorics.WitnessRigidity.SchurLetterModel

/-!
# An affine chart for all directions away from the target
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SchurCode
open Finset Submodule Module
open scoped Classical
noncomputable section

variable {I : Type*} {A B C D E H S T U : Code I} {x y z f g w v l r : I → ℚ}
variable {s t u : Finset I} {i j k o : I}
variable [Fintype I]

structure Chart (A : Code I) (o : I) (v : I → ℚ) : Prop extends Letter A o where
  mem : v ∈ A
  zero : v o = 0
  ne : ∀ i, i ≠ o → v i ≠ 0

def tag (A : Code I) (o : I) (v : I → ℚ) (i : I) : ↥A → ℚ :=
  fun x => (x.val i - x.val o) / v i

theorem Letter.chart (a : Letter A o) : ∃ v, Chart A o v := by
  let p : ↥(Ordinary o) → Code I := fun i => (LinearMap.proj i.val).ker
  have proper (i) : ¬cut A {o} ≤ p i := by
    obtain ⟨x,hx,ne⟩ := (not_twin a.one).mp (a.distinct (ordinary_iff.mp i.property))
    exact fun inc => ne (inc hx)
  obtain ⟨v,hv,n⟩ := avoid p proper
  obtain ⟨m,z⟩ := mem_cut.mp hv
  exact ⟨v,a,m,z o (mem_singleton_self _),fun i hi => n ⟨i,ordinary_iff.mpr hi⟩⟩

omit [Fintype I] in
theorem tag_value (v : I → ℚ) (o i : I) (hx : x ∈ A) :
    x i / v i = tag A o v i ⟨x,hx⟩ + x o * (v i)⁻¹ := by
  change _ = (x i - x o) / v i + _
  rw [← div_eq_mul_inv,← add_div,sub_add_cancel]

theorem Chart.recover (a : Chart A o v) (hi : i ≠ o) (hx : x ∈ A) :
    x i = x o + tag A o v i ⟨x,hx⟩ * v i := by
  change _ = x o + (x i - x o) / v i * v i
  rw [div_mul_cancel₀ _ (a.ne i hi),add_sub_cancel]

theorem Chart.twin (a : Chart A o v) (hi : i ≠ o) (hj : j ≠ o) :
    Twin A i j ↔ tag A o v i = tag A o v j ∧ (v i)⁻¹ = (v j)⁻¹ := by
  constructor
  · intro h
    refine ⟨funext fun x => ?_,congrArg Inv.inv (h _ a.mem)⟩
    simp only [tag,h _ x.property,h v a.mem]
  rintro ⟨e,same⟩ x hx
  rw [a.recover hi hx,a.recover hj hx,e,inv_injective same]

theorem Chart.shift (a : Chart A o v) (r : ℚ) :
    ∃ x ∈ A, x o = 1 ∧ ∀ i, i ≠ o → x i / v i = (v i)⁻¹ - r := by
  refine ⟨_,sub_mem a.one (A.smul_mem r a.mem),by simp [a.zero],?_⟩
  intro i hi
  simp only [Pi.sub_apply,Pi.one_apply,Pi.smul_apply,smul_eq_mul,sub_div,one_div,
    mul_div_cancel_right₀ _ (a.ne i hi)]

end

end Mettapedia.Combinatorics.WitnessRigidity.SchurCode
