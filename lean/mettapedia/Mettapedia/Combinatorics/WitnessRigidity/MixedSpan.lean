import Mettapedia.Combinatorics.WitnessRigidity.MixedQuiet

/-!
# The minimum derivative rank is inherited under exact deletion

In the matching basis a quiet site contributes its own direction. No
surviving column can use one of the removed basis vectors.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Mixed
open scoped Classical
open Finset Module Cross Cross.Ternary Turn Chord Mettapedia.Combinatorics.WitnessRigidity.NormalSpace Twins Detach
variable {I Y : Type*} [AddCommGroup Y] [Module F Y] [DecidableEq I]
  {d : Y} {L : Word I →ₗ[F] Y} {B : Word I →ₗ[F] Word I →ₗ[F] Y}
  {μ ν : Form Y} {i j : I} {c : Word I}
  {α β : Form Y} {k l : I}
variable [Fintype I]

theorem span_rest {P : Submodule F Y} {a b : I → P} {u : I → Bool}
    {T : (I → F) →ₗ[F] I → F} (ind : LinearIndependent F (select u a b))
    (p : presentation u T a b) (h : Matching u T) {S : Finset I}
    (q : ∀ i ∈ S, b i = 0 ∨ a i = 0) (n : j ∉ S) :
    let U := Submodule.span F (Set.range (fun k : Rest S => (select u a b k).val))
    (a j : Y) ∈ U ∧ (b j : Y) ∈ U := by
  intro U
  have selected (i : I) (m : i ∉ S) : (select u a b i).val ∈ U :=
    Submodule.subset_span ⟨⟨i,m⟩,rfl⟩
  have rest (i : I) (v : entry T i j ≠ 0) : i ∉ S := by
    intro m
    have t : select u b a i ≠ 0 := by
      rw [p.value h (h.swap v)]
      exact smul_ne_zero (neg_ne_zero.mpr (h.swap v)) (ind.ne_zero j)
    have w := ind.ne_zero i
    have r := q i m
    cases e : u i <;> simp only [select,e,Bool.false_eq_true,↓reduceIte] at w t <;> tauto
  have both : (select u b a j).val ∈ U := by
    have e := eq_neg_of_add_eq_zero_right (p.column j)
    rw [e,Submodule.coe_neg,Submodule.coe_sum]
    apply U.neg_mem
    apply U.sum_mem
    intro i _
    by_cases v : entry T i j = 0
    · simp [v]
    exact U.smul_mem _ (selected i (rest i v))
  have one := selected j n
  cases e : u j <;> simp only [select,e,Bool.false_eq_true,↓reduceIte] at one both <;>
    exact ⟨by assumption,by assumption⟩

theorem span_padded {S : Finset I} {J : Word I →ₗ[F] Y} (s : signs c)
    {U : Submodule F Y} (columns : ∀ j ∉ S, radial J c j ∈ U ∧ vertical J j ∈ U)
    (x : Word (Rest S)) : J (pad S x) ∈ U := by
  have m : pad S x = ∑ j, ray (pad S x) j := by
    funext j
    simp [ray,Finset.sum_apply,Pi.single_apply]
  rw [m,map_sum]
  apply U.sum_mem
  intro j _
  by_cases n : j ∈ S
  · simp [ray,pad_zero x n]
  obtain ⟨u,v⟩ := columns j n
  obtain ⟨a,b,e⟩ := (by decide : ∀ z w : F × F, z.1+z.2 ≠ 0 →
    ∃ a b : F, w = a • z + b • ((1,-1) : F × F)) _ ((pad S x) j) (s j)
  have f : ray (pad S x) j = a • ray c j + b • upright j := by
    funext i
    by_cases t : i = j
    · simpa only [t,ray,upright,Pi.single_eq_same,Pi.add_apply,Pi.smul_apply] using e
    simp [ray,t,upright]
  rw [f,map_add,map_smul,map_smul]
  exact U.add_mem (U.smul_mem _ u) (U.smul_mem _ v)

end Mettapedia.Combinatorics.WitnessRigidity.Mixed
