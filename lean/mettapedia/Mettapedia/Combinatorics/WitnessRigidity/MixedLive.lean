import Mettapedia.Combinatorics.WitnessRigidity.MixedVanish

/-!
# The displaced curved site still needs a partner
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Mixed
open scoped Classical
open Finset Module Cross Cross.Ternary Turn Chord NormalSpace Twins
variable {I Y : Type*} [AddCommGroup Y] [Module F Y] [DecidableEq I]
  {d : Y} {L : Word I →ₗ[F] Y} {B : Word I →ₗ[F] Word I →ₗ[F] Y}
  {μ ν : Form Y} {i j : I} {c : Word I}
  {α β : Form Y} {k l : I}
variable [Fintype I]

omit [Fintype I] in
theorem simple_step (i j : I) (x : F) : up I (step i j x 0) = x • upright i := by
  simp [step,stepPair,up_unit]

theorem Frame.radial (h : Frame d L B c i j α β) :
    A L B (rise c i (-β (E B i i))) i ≠ 0 := by
  let b := β (E B i i)
  let w := step i j b 0
  have n : b ≠ 0 := h.read.2.2.1
  have u : b*b = 1 := (by decide : ∀ a : F, a ≠ 0 → a*a=1) b n
  have r : β (change L B c w i) = -b := (h.three 0).2.1
  have a : β (polar B w i) = 1 := by
    simp only [w,step,step_polar,mul_zero,zero_mul,add_zero]
    exact u
  have z : w i = b := by simp [w,step,stepPair,unit]
  have e : rise c i (-b) = c + (-1:F) • up I w := by simp [w,simple_step,rise]
  intro q
  change A L B (rise c i (-b)) i = 0 at q
  rw [e,shiftA] at q
  have t := congrArg β q
  simp only [map_add,map_smul,smul_eq_mul,h.u,r,a,z,map_zero] at t
  exact n ((by decide : ∀ x : F, 0 + (-1)*(-x) + (-1)*(-1)*x*1 = 0 → x = 0) _ t)

theorem Frame.stable (h : Frame d L B c i j α β) (x : F) :
    D L B (rise c i x) j = D L B c j := by
  rw [rise_D,show crossTerm B (upright i) (upright j) = 0 from h.polar_zero,smul_zero,add_zero]

theorem Frame.square_mem (h : Frame d L B c i j α β) {t : F} (n : t ≠ 0) :
    E B i i ∈ VSpace L B (rise c i t) := by
  let V := VSpace L B (rise c i t)
  have r : D L B c j ∈ V := h.stable t ▸ vmem L B (rise c i t) j
  obtain ⟨e,_,o⟩ := h.link.rel.symm
  have b : D L B c i ∈ V := o.symm ▸ V.smul_mem e r
  have v := vmem L B (rise c i t) i
  rw [rise_D] at v
  exact (Submodule.smul_mem_iff V n).mp ((V.add_mem_iff_right b).mp v)

theorem Frame.live (h : Frame d L B c i j α β) {t : F} (n : t ≠ 0) :
    D L B (rise c i (-t)) i ≠ 0 := by
  intro z
  have e : D L B (rise c i t) i = -D L B c i := by
    rw [rise_D,neg_smul] at z
    rw [rise_D]
    linear_combination (norm := abel) third (D L B c i) - z
  have l : Link (D L B (rise c i t)) i j := by
    refine ⟨h.link.diff,by rw [e];exact neg_ne_zero.mpr h.link.nz,?_⟩
    rw [h.stable,e]
    exact h.link.rel.trans ⟨-1,by decide,by simp⟩
  have top := (h.test.pattern (rise_signs h.sign i t)).same l
  have cur := (h.test.pattern h.sign).same h.link
  rw [rise_A,rise_A,ite_eq_left rfl,ite_eq_right h.link.diff,add_zero] at top
  let x := rise c i (-t)
  have v := (RSpace L B x).sub_mem (rmem L B x i) (rmem L B x j)
  have q : A L B x i - A L B x j = t • D L B (rise c i t) i := by
    unfold x
    rw [rise_A,rise_A,ite_eq_left rfl,ite_eq_right h.link.diff,z,smul_zero,neg_smul,neg_smul]
    linear_combination (norm := abel) cur + cur - top
  rw [q] at v
  have k := (Submodule.smul_mem_iff (RSpace L B x) n).mp v
  rw [e,Submodule.neg_mem_iff] at k
  obtain ⟨a,_,o⟩ := h.link.rel.symm
  have m : D L B c j ∈ VSpace L B x := h.stable (-t) ▸ vmem L B x j
  exact h.link.nz (Submodule.disjoint_def.mp (NormalSpace.disjoint h.test
    (rise_signs h.sign i (-t))) _ k (o.symm ▸ (VSpace L B x).smul_mem a m))

end Mettapedia.Combinatorics.WitnessRigidity.Mixed
