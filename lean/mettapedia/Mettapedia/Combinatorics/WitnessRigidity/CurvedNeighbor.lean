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

theorem Transverse.value_of (h : Transverse L B c i j e μ) (nz : E B i i ≠ 0)
    (p : Test d L B) : A L B c i = -E B i i := by
  have v := radial_sum L B c i
  rwa [h.inactive_of nz p one_ne_zero,h.inactive_of nz p (neg_ne_zero.mpr one_ne_zero),
    add_zero,add_zero] at v

theorem Transverse.other_of (h : Transverse L B c i j e μ) (nz : E B i i ≠ 0)
    (p : Test d L B) (l : Link (D L B c) i j) {t : F} (n : t ≠ 0) :
    A L B (rise c i t) j = 0 := by
  have s := rise_signs h.sign i t
  have u := Mixed.equal p h.sign l
  have nj : E B j j ≠ 0 := u ▸ nz
  have a : μ (E B j j) = 0 := u ▸ h.kill
  have y : μ (D L B (rise c i t) j) ≠ 0 := by
    rw [h.shift,map_smul,map_sub,map_smul,h.kill,smul_zero,sub_zero]
    exact smul_ne_zero h.ne h.read
  have w : E B j j ∈ VSpace L B (rise c i t) := u ▸ h.member n
  by_contra v
  obtain ⟨k,g⟩ := (p.pattern s).match_of_both j (fun e => y (by rw [e,map_zero])) v
  obtain ⟨f,b,r⟩ := g.rel
  have m : Transverse L B (rise c i t) j k f μ :=
    ⟨s,b,r,Mixed.orientation p s g nj (Mixed.equal p s g) b r w,a,y⟩
  have z := rmem L B (rise c i t) j
  rw [m.value_of nj p,Submodule.neg_mem_iff] at z
  exact nj (Submodule.disjoint_def.mp (NormalSpace.disjoint p s) _ z w)

theorem Transverse.impossible_of (h : Transverse L B c i j e μ) (nz : E B i i ≠ 0)
    (p : Test d L B) (l : Link (D L B c) i j) : False := by
  have z := neighbor_sum L B c l.diff
  rw [h.other_of nz p l one_ne_zero,h.other_of nz p l (neg_ne_zero.mpr one_ne_zero),
    add_zero,add_zero] at z
  exact (p.pattern h.sign).active l.symm z

theorem in_line_of (nz : E B i i ≠ 0) (p : Test d L B) (s : signs c)
    (l : Link (D L B c) i j) (ne : e ≠ 0) (o : D L B c j = e • D L B c i)
    (g : E B i j = -(e • E B i i)) :
    D L B c i ∈ Submodule.span F {E B i i} := by
  by_contra v
  obtain ⟨μ,a,b⟩ := Submodule.exists_le_ker_of_notMem v
  have h : Transverse L B c i j e μ :=
    ⟨s,ne,o,g,b (Submodule.subset_span (Set.mem_singleton _)),a⟩
  exact h.impossible_of nz p l

theorem Transverse.value (h : Transverse L B c i j e μ) (nz : Nonzero B)
    (p : Test d L B) : A L B c i = -E B i i :=
  h.value_of (nz i) p

theorem Transverse.other (h : Transverse L B c i j e μ) (nz : Nonzero B)
    (p : Test d L B) (l : Link (D L B c) i j) {t : F} (n : t ≠ 0) :
    A L B (rise c i t) j = 0 :=
  h.other_of (nz i) p l n

theorem Transverse.impossible (h : Transverse L B c i j e μ) (nz : Nonzero B)
    (p : Test d L B) (l : Link (D L B c) i j) : False :=
  h.impossible_of (nz i) p l

theorem in_line (nz : Nonzero B) (p : Test d L B) (s : signs c)
    (l : Link (D L B c) i j) (ne : e ≠ 0) (o : D L B c j = e • D L B c i)
    (g : E B i j = -(e • E B i i)) :
    D L B c i ∈ Submodule.span F {E B i i} :=
  in_line_of (nz i) p s l ne o g

end Mettapedia.Combinatorics.WitnessRigidity.Curved
