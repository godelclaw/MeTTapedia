import Mettapedia.Combinatorics.WitnessRigidity.ChordClassification

/-!
# Comparing paired observations at opposite points
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.NormalSpace
open scoped Classical
open Finset Module Cross Cross.Ternary Turn Chord
variable {I Y : Type*} [AddCommGroup Y] [Module F Y] [DecidableEq I]
  {d : Y} {L : Word I →ₗ[F] Y} {B : Word I →ₗ[F] Word I →ₗ[F] Y}
  {μ ν : Form Y} {i j : I} {c : Word I}

omit [DecidableEq I] in
theorem parity {a v : I → Y} (p : Pattern a v)
    (w : Y → Y → ZMod 2) (l : ∀ x, w 0 x = 0) (r : ∀ x, w x 0 = 0)
    (same : ∀ a x y, along y x → w a y = w a x) (S : Finset I)
    (closed : ∀ i ∈ S, ∀ j, Link v i j → j ∈ S) :
    ∑ i ∈ S, w (a i) (v i) = 0 := by
  let T := S.filter fun i => w (a i) (v i) ≠ 0
  have pair (i) (m : i ∈ T) : ∃ j, Link v i j := by
    obtain ⟨_,e⟩ := mem_filter.mp m
    exact p.match_of_both i (fun g => e (by rw [g,r])) (fun g => e (by rw [g,l]))
  choose f h using pair
  have eq (i) (m : i ∈ T) : w (a (f i m)) (v (f i m)) = w (a i) (v i) :=
    (congrArg (fun x => w x (v (f i m))) (p.same (h i m)).symm).trans
      (same _ _ _ (h i m).rel)
  have mem (i) (m : i ∈ T) : f i m ∈ T := by
    obtain ⟨z,e⟩ := mem_filter.mp m
    exact mem_filter.mpr ⟨closed i z _ (h i m),by rw [eq];exact e⟩
  rw [← sum_subset (show T ⊆ S from filter_subset _ _) (by
    intro i hi hv
    exact of_not_not fun e => hv (mem_filter.mpr ⟨hi,e⟩) : ∀ i ∈ S, i ∉ T → w (a i) (v i) = 0)]
  refine sum_involution f ?_ (fun i m _ => (h i m).diff) mem
    (fun i m => p.unique (h _ _) (h i m).symm)
  intro i m
  rw [eq i m]
  exact (by decide : ∀ a : ZMod 2, a+a=0) _

def color (t x y : F) : ZMod 2 := if y = 0 then 0 else hit t x

variable [Fintype I]

omit [DecidableEq I] in
theorem probe {a v : I → Y} (p : Pattern a v) (μ ν : Form Y) {t : F} (n : t ≠ 0) :
    ∑ i, color t (μ (a i)) (ν (v i)) = 0 := by
  apply parity p (fun x y => color t (μ x) (ν y)) _ _ _ _ (fun _ _ _ _ => mem_univ _)
  · intro y
    simp [color,hit,n.symm]
  · intro x
    simp [color]
  rintro x u _ ⟨s,e,rfl⟩
  simp [color,map_smul,smul_eq_mul,e]

end Mettapedia.Combinatorics.WitnessRigidity.NormalSpace
