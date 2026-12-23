import Mettapedia.Combinatorics.WitnessRigidity.MixedLive

/-!
# A partner with zero mixed coefficient cannot supply either required label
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

theorem Frame.requires (h : Frame d L B c i j α β) {k : I}
    (l : Link (D L B (rise c i (-β (E B i i)))) i k) : E B i k ≠ 0 := by
  let b := β (E B i i)
  have bn : b ≠ 0 := h.read.2.2.1
  let x := rise c i (-b)
  intro z
  have stable : D L B x k = D L B c k := by
    unfold x
    rw [rise_D,show crossTerm B (upright i) (upright k) = 0 from z,
      smul_zero,add_zero]
  have a : D L B c k ≠ 0 := stable ▸ l.symm.nz
  have ki : k ≠ i := l.diff
  have t : β (D L B x i) = 0 := by
    unfold x
    rw [rise_D,map_add,map_smul,h.v,smul_eq_mul]
    exact (by decide : ∀ b : F, b ≠ 0 → 1 + -b*b = 0) _ bn
  have kj : k ≠ j := by
    intro e
    have q := read_zero l.rel β t
    rw [stable,e] at q
    exact (read_ne h.link.rel β (by rw [h.v];decide)) q
  obtain ⟨ν,m,y⟩ := (probes h.test h.sign).vertical k a
  have v : ν (D L B c i) = 0 :=
    y i (fun r => kj ((h.test.pattern h.sign).unique ⟨ki,h.link.nz,r.symm⟩ h.link))
  have g : ν (E B i i) ≠ 0 := by
    intro e
    have q : ν (D L B x i) = 0 := by
      unfold x
      rw [rise_D,map_add,map_smul,v,show ν (crossTerm B (upright i) (upright i)) = 0 from e,
        smul_zero,zero_add]
    have w := read_zero l.rel ν q
    rw [stable] at w
    exact m w
  have r : ν (E B i j) = 0 := by rw [h.polar_zero,map_zero]
  obtain ⟨U,V,_,uz,vn,req,other⟩ := h.labels v
  have w : b * ν (E B i i) + 0 * ν (E B i j) ≠ 0 := by simpa using mul_ne_zero bn g
  obtain ⟨a₁,_,_,n₁,p₁,q₁⟩ := req 0 w
  obtain ⟨a₂,_,_,n₂,p₂,q₂⟩ := other 0 (iff_of_false w (not_not.mpr r))
  have rel (l : I) (n : ν (D L B c l) ≠ 0) (m : ν (polar B (step i j b 0) l) ≠ 0) :
      Link (D L B c) k l := by
    refine ⟨?_,a,Classical.byContradiction fun t => n (y l t)⟩
    intro g
    apply m
    rw [g,step,step_polar,z,map_zero,mul_zero,mul_zero,zero_mul,zero_add]
  obtain rfl := (h.test.pattern h.sign).unique (rel a₁ n₁ p₁) (rel a₂ n₂ p₂)
  exact vn ((congrArg Prod.snd (q₁.symm.trans q₂)).trans uz)

end Mettapedia.Combinatorics.WitnessRigidity.Mixed
