import Mettapedia.Combinatorics.WitnessRigidity.AnisotropicPairs

/-!
# Three vertical directions in a plane
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Curved
open scoped Classical
open Finset Module Cross Cross.Ternary Turn Chord NormalSpace Twins Anisotropic
variable {I Y : Type*} [AddCommGroup Y] [Module F Y] [DecidableEq I]
  {d : Y} {L : Word I →ₗ[F] Y} {B : Word I →ₗ[F] Word I →ₗ[F] Y}
  {μ ν : Form Y} {i j : I} {c : Word I} {e : F} {α β : Form Y}

variable {b u : Y} {a v : I → Y} {k : I}

omit [DecidableEq I] in
theorem apart (z : μ u = 0) (d : μ b ≠ 0) (n : u ≠ 0) :
    ¬ along (b+u) b := by
  rintro ⟨t,_,e⟩
  have g : (1:F)*μ b = t*μ b := by
    simpa [z] using congrArg μ e
  rw [← mul_right_cancel₀ d g,one_smul] at e
  exact n (add_left_cancel (e.trans (add_zero _).symm))

omit [DecidableEq I] in
theorem three_lines (p : Probes a v) (z : μ u = 0) (d : μ b ≠ 0) (n : u ≠ 0)
    (x : along (v i) (b+u)) (y : along (v j) (b-u)) (w : along (v k) b) : False := by
  have live := read_ne w μ d
  obtain ⟨f,g,h⟩ := p.vertical k (fun e => live (by rw [e,map_zero]))
  have q : f (b+u) = 0 :=
    read_zero x.symm f (h i (fun t => apart z d n (x.symm.trans (t.trans w))))
  have m : f (b-u) = 0 :=
    read_zero y.symm f (h j (fun t => apart (show μ (-u) = 0 by simp [z]) d
      (neg_ne_zero.mpr n) (by rw [← sub_eq_add_neg]; exact y.symm.trans (t.trans w))))
  apply g
  apply read_zero w
  rw [map_add] at q
  rw [map_sub] at m
  rw [← sub_eq_zero.mp m] at q
  exact no_two q

omit [DecidableEq I] in
theorem contains {P : Submodule F Y} (x : b+u ∈ P) (y : b-u ∈ P) : u ∈ P := by
  have d : b+u-(b-u) = -u := by rw [← twice];abel
  have g := P.sub_mem x y
  rwa [d,Submodule.neg_mem_iff] at g

end Mettapedia.Combinatorics.WitnessRigidity.Curved
