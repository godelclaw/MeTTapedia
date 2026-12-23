import Mettapedia.Combinatorics.WitnessRigidity.ChordCoordinates

/-!
# From the derivative matching to a full family of affine directions
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Chord
open scoped Classical
open Finset Module Cross Cross.Ternary Turn
variable {I Y : Type*} [AddCommGroup Y] [Module F Y] [DecidableEq I]
  {d : Y} {L : Word I →ₗ[F] Y} {B : Word I →ₗ[F] Word I →ₗ[F] Y}
  {μ : Form Y} {i j : I} {c : Word I}

omit [DecidableEq I] in
theorem paired_hits {a v : I → Y} (p : Pattern a v) (μ : Form Y)
    (S : Finset I) (s : ∀ i, i ∈ S ↔ μ (v i) ≠ 0) {t : F} (n : t ≠ 0) :
    ∑ i ∈ S, hit t (μ (a i)) = 0 := by
  let T := S.filter fun i => μ (a i) = t
  have pair (i) (m : i ∈ T) : ∃ j, Link v i j := by
    obtain ⟨z,e⟩ := mem_filter.mp m
    apply p.match_of_both
    · exact fun g => (s i |>.mp z) (by rw [g,map_zero])
    exact fun g => n (e.symm.trans (by rw [g,map_zero]))
  choose f h using pair
  have mem (i) (m : i ∈ T) : f i m ∈ T := by
    obtain ⟨z,e⟩ := mem_filter.mp m
    refine mem_filter.mpr ⟨(s _).mpr ?_,by rw [← p.same (h i m),e]⟩
    obtain ⟨c,nz,g⟩ := (h i m).rel
    rw [g,map_smul,smul_eq_mul]
    exact mul_ne_zero nz ((s _).mp z)
  rw [← sum_subset (show T ⊆ S from filter_subset _ _) (by
    intro i hi hv
    exact ite_eq_right (fun e => hv (mem_filter.mpr ⟨hi,e⟩)) : ∀ i ∈ S, i ∉ T → hit t (μ (a i)) = 0)]
  refine sum_involution f ?_ (fun i m _ => (h i m).diff) mem
    (fun i m => p.unique (h _ _) (h i m).symm)
  intro i m
  rw [← p.same (h i m)]
  exact (by decide : ∀ a : ZMod 2, a+a=0) _

theorem Blind.opposite (h : Blind μ B) (L : Word I →ₗ[F] Y) (t : I → F) (s : bright t)
    (i : I) : ∃ t', bright t' ∧ t' i = -t i ∧ height μ L B t' i = height μ L B t i := by
  let t' := Function.update t i (-t i)
  have e : base t' = flip (base t) i := by
    ext k <;> by_cases n : k = i <;> simp [t',Turn.flip,ray,base,n,twice]
  refine ⟨t',?_,by simp [t'],?_⟩
  · intro j
    by_cases m : j = i
    · subst j; simpa [t'] using s i
    simp [t',m,s j]
  have z : μ (R B (base t) i i) = 0 := by
    rw [R,ray_base]
    have v := h.own i
    simp [crossTerm] at v
    simp [crossTerm,← mul_add,v]
  rw [height,e,turn_D,map_add,z,add_zero]
  rfl

variable [Fintype I]

theorem Blind.paired (h : Blind μ B) (p : Test d L B) (t : I → F) (s : bright t) :
    Paired (active (height μ L B t)) (slope (row μ B) t (height μ L B t)) (start μ L B t) := by
  constructor
  · intro i hi g
    apply (mem_filter.mp hi).2
    exact (h.own_slope _ _ _).symm.trans (LinearMap.congr_fun g _)
  intro a n y
  simp_rw [← h.affine]
  exact paired_hits (p.pattern (sign_word s y)) μ _ (by
    intro i
    simp [active,h.height_eq]) n

theorem Blind.full (h : Blind μ B) (p : Test d L B) :
    Full (rows (row μ B) (height μ L B)) :=
  full_rows (h.opposite L) (h.paired p)

end Mettapedia.Combinatorics.WitnessRigidity.Chord
