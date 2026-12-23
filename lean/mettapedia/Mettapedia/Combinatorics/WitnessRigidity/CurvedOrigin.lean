import Mettapedia.Combinatorics.WitnessRigidity.CurvedMatched

/-!
# A nonzero vertical square eliminates the linear term along its line
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Curved
open scoped Classical
open Finset Module Cross Cross.Ternary Turn Chord NormalSpace Twins Anisotropic
variable {I Y : Type*} [AddCommGroup Y] [Module F Y] [DecidableEq I]
  {d : Y} {L : Word I →ₗ[F] Y} {B : Word I →ₗ[F] Word I →ₗ[F] Y}
  {μ ν : Form Y} {i j : I} {c : Word I} {e : F} {α β : Form Y}

variable [Fintype I]

theorem origin (nz : Nonzero B) (p : Test d L B) (i : I) :
    L (upright i) ∈ Submodule.span F {E B i i} := by
  let U := Submodule.span F {E B i i}
  let x := centre (fun _ : I => 0)
  have s : signs x := centre_signs _
  have g : signs (-x) := by
    intro k
    simp [x,centre]
  have v : D L B x i + D L B (-x) i = -L (upright i) := by
    simp only [D,Ternary.vertical,jacobian,LinearMap.add_apply,LinearMap.flip_apply,
      map_neg,LinearMap.neg_apply,upright]
    linear_combination (norm := abel) third (L (Pi.single i (1,-1)))
  have a := U.add_mem (line nz p s i) (line nz p g i)
  rwa [v,Submodule.neg_mem_iff] at a

theorem at_zero (p : Test d L B) (i : I) (h : L (upright i) ∈ Submodule.span F {E B i i}) :
    L (upright i) = 0 := by
  obtain ⟨t,q⟩ := Submodule.mem_span_singleton.mp h
  have a : legal (0 : Word I) := by intro i; change ((0,0) : F × F) ≠ _ ∧ ((0,0) : F × F) ≠ _; decide
  have e : E B i i = -B (upright i) (upright i) := twice _
  rw [← q,e]
  rcases (by decide : ∀ t : F, t = 0 ∨ t = 1 ∨ t = -1) t with rfl|rfl|rfl
  · rw [zero_smul]
  · have g : ¬legal (upright i) := by
      intro b
      apply (b i).1
      rw [upright,Pi.single_eq_same]
      decide
    exact (p.sep _ a _ g (by simp [eval,← q,e])).elim
  have g : ¬legal (-upright i) := by
    intro b
    apply (b i).2
    rw [Pi.neg_apply,upright,Pi.single_eq_same]
    decide
  exact (p.sep _ a _ g (by simp [eval,← q,e])).elim

theorem iff_zero (p : Test d L B) :
    Nonzero B ↔ L = 0 := by
  refine ⟨fun h => (Anisotropic.equivalence p).mp (fun i => at_zero p i (origin h p i)),?_⟩
  exact fun z => ((Anisotropic.criterion p).mpr z).nz

theorem independent (p : Test d L B) :
    (∀ i, Chord.square B i ≠ 0) ↔ LinearIndependent F (Chord.square B) := by
  refine ⟨fun h => ?_,fun h => h.ne_zero⟩
  have g : Nonzero B := by simpa [Nonzero,E,diagonal_value] using h
  exact Anisotropic.independence ((Anisotropic.criterion p).mpr ((iff_zero p).mp g)) p

end Mettapedia.Combinatorics.WitnessRigidity.Curved
