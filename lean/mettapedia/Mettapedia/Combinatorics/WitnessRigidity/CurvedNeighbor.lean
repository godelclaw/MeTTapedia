import Mettapedia.Combinatorics.WitnessRigidity.CurvedTransverse

/-!
# A polar coefficient parallel to the common square forces a vertical line
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Curved
open scoped Classical
open Finset Module Cross Cross.Ternary Turn Chord NormalSpace Twins Anisotropic
variable {I Y : Type*} [AddCommGroup Y] [Module F Y] [DecidableEq I]
  {d : Y} {L : Word I →ₗ[F] Y} {B : Word I →ₗ[F] Word I →ₗ[F] Y}
  {μ ν : Form Y} {i j : I} {c : Word I} {e : F} {α β : Form Y}

variable [Fintype I]

theorem Transverse.value (h : Transverse L B c i j e μ) (nz : Nonzero B)
    (p : Test d L B) : A L B c i = -E B i i := by
  have v := radial_sum L B c i
  rwa [h.inactive nz p one_ne_zero,h.inactive nz p (neg_ne_zero.mpr one_ne_zero),
    add_zero,add_zero] at v

theorem Transverse.other (h : Transverse L B c i j e μ) (nz : Nonzero B)
    (p : Test d L B) (l : Link (D L B c) i j) {t : F} (n : t ≠ 0) :
    A L B (rise c i t) j = 0 := by
  have s := rise_signs h.sign i t
  have u := same nz p h.sign l
  have a : μ (E B j j) = 0 := u ▸ h.kill
  have y : μ (D L B (rise c i t) j) ≠ 0 := by
    rw [h.shift,map_smul,map_sub,map_smul,h.kill,smul_zero,sub_zero]
    exact smul_ne_zero h.ne h.read
  have w : E B j j ∈ VSpace L B (rise c i t) := u ▸ h.member n
  by_contra v
  obtain ⟨k,g⟩ := (p.pattern s).match_of_both j (fun e => y (by rw [e,map_zero])) v
  obtain ⟨f,b,r⟩ := g.rel
  have m : Transverse L B (rise c i t) j k f μ :=
    ⟨s,b,r,vertical nz p s g b r w,a,y⟩
  have z := rmem L B (rise c i t) j
  rw [m.value nz p,Submodule.neg_mem_iff] at z
  exact nz j (Submodule.disjoint_def.mp (NormalSpace.disjoint p s) _ z w)

theorem Transverse.impossible (h : Transverse L B c i j e μ) (nz : Nonzero B)
    (p : Test d L B) (l : Link (D L B c) i j) : False := by
  have z := neighbor_sum L B c l.diff
  rw [h.other nz p l one_ne_zero,h.other nz p l (neg_ne_zero.mpr one_ne_zero),
    add_zero,add_zero] at z
  exact (p.pattern h.sign).active l.symm z

theorem in_line (nz : Nonzero B) (p : Test d L B) (s : signs c)
    (l : Link (D L B c) i j) (ne : e ≠ 0) (o : D L B c j = e • D L B c i)
    (g : E B i j = -(e • E B i i)) :
    D L B c i ∈ Submodule.span F {E B i i} := by
  by_contra v
  obtain ⟨μ,a,b⟩ := Submodule.exists_le_ker_of_notMem v
  have h : Transverse L B c i j e μ :=
    ⟨s,ne,o,g,b (Submodule.subset_span (Set.mem_singleton _)),a⟩
  exact h.impossible nz p l

end Mettapedia.Combinatorics.WitnessRigidity.Curved
