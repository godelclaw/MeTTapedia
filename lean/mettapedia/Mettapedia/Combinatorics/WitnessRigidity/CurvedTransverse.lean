import Mettapedia.Combinatorics.WitnessRigidity.CurvedOrientation

/-!
# A transverse pair cannot give a second partner after a shift
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Curved
open scoped Classical
open Finset Module Cross Cross.Ternary Turn Chord NormalSpace Twins Anisotropic
variable {I Y : Type*} [AddCommGroup Y] [Module F Y] [DecidableEq I]
  {d : Y} {L : Word I →ₗ[F] Y} {B : Word I →ₗ[F] Word I →ₗ[F] Y}
  {μ ν : Form Y} {i j : I} {c : Word I} {e : F} {α β : Form Y}

variable [Fintype I]

structure Transverse (L : Word I →ₗ[F] Y) (B : Word I →ₗ[F] Word I →ₗ[F] Y)
    (c : Word I) (i j : I) (e : F) (μ : Form Y) : Prop where
  sign : signs c
  ne : e ≠ 0
  orient : D L B c j = e • D L B c i
  slope : E B i j = -(e • E B i i)
  kill : μ (E B i i) = 0
  read : μ (D L B c i) ≠ 0

variable (h : Transverse L B c i j e μ)
include h

omit [Fintype I] in
theorem Transverse.shift (t : F) :
    D L B (rise c i t) j = e • (D L B c i - t • E B i i) :=
  move B L c i j e t h.orient h.slope

omit [Fintype I] in
theorem Transverse.member {t : F} (n : t ≠ 0) : E B i i ∈ VSpace L B (rise c i t) := by
  have x := vmem L B (rise c i t) i
  have y := vmem L B (rise c i t) j
  rw [h.shift] at y
  rw [rise_D] at x
  have a : t • E B i i ∈ VSpace L B (rise c i t) :=
    contains x ((Submodule.smul_mem_iff _ h.ne).mp y)
  exact (Submodule.smul_mem_iff _ n).mp a

theorem Transverse.inactive_of (nz : E B i i ≠ 0) (p : Test d L B) {t : F} (n : t ≠ 0) :
    A L B (rise c i t) i = 0 := by
  have a : μ (t • E B i i) = 0 := by rw [map_smul,h.kill,smul_zero]
  have live : D L B (rise c i t) i ≠ 0 := by
    intro g
    rw [rise_D] at g
    apply h.read
    have q := congrArg μ g
    rw [map_add,map_zero,show μ (t • crossTerm B (upright i) (upright i)) = 0 from a,add_zero] at q
    exact q
  by_contra v
  have s := rise_signs h.sign i t
  obtain ⟨k,l⟩ := (p.pattern s).match_of_both i live v
  obtain ⟨u,b,r⟩ := l.rel
  have q := Mixed.orientation p s l nz (Mixed.equal p s l) b r (h.member n)
  have f : D L B (rise c i (-t)) k = u • D L B c i := by
    have w : rise c i (-t) = rise (rise c i t) i t := by
      unfold rise
      rw [add_assoc,← add_smul,twice]
    rw [w,move B L _ i k u t r q,rise_D]
    exact congrArg (fun y : Y => u • y) (add_sub_cancel_right _ _)
  have d : D L B (rise c i (-t)) i = D L B c i - t • E B i i := by
    rw [rise_D,neg_smul,sub_eq_add_neg];rfl
  have y := h.shift (-t)
  rw [neg_smul,sub_neg_eq_add] at y
  exact three_lines (probes p (rise_signs h.sign i (-t))) a h.read (smul_ne_zero n nz)
    (i := j) (j := i) (k := k) ⟨e,h.ne,y⟩ ⟨1,one_ne_zero,by rw [one_smul,d]⟩ ⟨u,b,f⟩

theorem Transverse.inactive (nz : Nonzero B) (p : Test d L B) {t : F} (n : t ≠ 0) :
    A L B (rise c i t) i = 0 :=
  h.inactive_of (nz i) p n

end Mettapedia.Combinatorics.WitnessRigidity.Curved
