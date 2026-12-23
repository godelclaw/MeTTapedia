import Mettapedia.Combinatorics.WitnessRigidity.MixedDemand

/-!
# An outside site cannot supply both occurrences of the displaced label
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

theorem Frame.sources (h : Frame d L B c i j α β) {ν : Form Y}
    (v : ν (D L B c i) = 0) (n : ν (E B i j) ≠ 0) :
    ∃ k l, k ≠ l ∧ ν (D L B c k) ≠ 0 ∧ ν (D L B c l) ≠ 0 ∧
      moveAt L B c i j α β 0 1 k = (1,0) ∧ moveAt L B c i j α β 0 1 l = (-1,0) := by
  have a : need L B c i j α β ν 0 1 (1,0) := by
    apply h.supply ν 0 1 (by decide)
    rw [h.zero.1,h.zero.2,v,read_zero h.link.rel ν v,pulse_zero,pulse_zero]
    simp [n,seen]
    decide
  have b : need L B c i j α β ν 0 1 (-1,0) := by
    apply h.supply ν 0 1 (by decide)
    rw [h.zero.1,h.zero.2,v,read_zero h.link.rel ν v,pulse_zero,pulse_zero]
    simp [n,seen]
    decide
  obtain ⟨k,_,_,r,_,e⟩ := a
  obtain ⟨l,_,_,s,_,f⟩ := b
  refine ⟨k,l,?_,r,s,e,f⟩
  rintro rfl
  exact (by decide : ((1,0) : Label) ≠ (-1,0)) (e.symm.trans f)

theorem at_two_heights {x y : F} (n : x ≠ y) {a z t : Label}
    (e : a + x • z = t) (f : a + y • z = t) : z = 0 := by
  have u : (x-y) • z = 0 := by rw [sub_smul,add_left_cancel (e.trans f.symm),sub_self]
  exact (smul_eq_zero.mp u).resolve_left (sub_ne_zero.mpr n)

theorem Frame.polar_zero (h : Frame d L B c i j α β) : E B i j = 0 := by
  by_contra z
  have a : E B i j ∉ Submodule.span F {D L B c i} := by
    intro g
    obtain ⟨t,e⟩ := Submodule.mem_span_singleton.mp g
    have q := h.read.2.2.2
    rw [← e,map_smul,h.v,smul_eq_mul,mul_one] at q
    exact z (by rw [← e,q,zero_smul])
  obtain ⟨ν,v,n,s⟩ := sparse h.test h.sign a
  obtain ⟨k,l,b,r,t,e,f⟩ := h.sources v n
  have u (m : I) (y : ν (D L B c m) ≠ 0) :
      moveAt L B c i j α β 0 1 m ≠ 0 ∧ (moveAt L B c i j α β 0 1 m).2 = 0 := by
    rcases s.two (h.test.pattern h.sign) r t b y with rfl|rfl
    · rw [e];decide
    · rw [f];decide
  obtain ⟨U,V,_,uz,vn,req,other⟩ := h.labels v
  let x := β (E B i i)
  let w (y : F) := x*ν (E B i i) + y*ν (E B i j)
  obtain ⟨y,z,o,ny,nz,ne,zero⟩ :
      ∃ y z o : F, w y ≠ 0 ∧ w z ≠ 0 ∧ y ≠ z ∧ w o = 0 :=
    (by decide : ∀ a b : F, b ≠ 0 → ∃ y z o : F,
      a+y*b ≠ 0 ∧ a+z*b ≠ 0 ∧ y ≠ z ∧ a+o*b = 0) (x*ν (E B i i)) _ n
  obtain ⟨m,_,_,vm,_,em⟩ := req y ny
  obtain ⟨p,_,_,vp,_,ep⟩ := req z nz
  obtain ⟨q,_,_,vq,_,eq⟩ := other o (iff_of_true zero n)
  rw [move_linear] at em ep eq
  have d : m ≠ p := by
    rintro rfl
    exact (u m vm).1 (at_two_heights ne em ep)
  have different (j' : I) (v' : ν (D L B c j') ≠ 0) (y : F)
      (e' : moveAt L B c i j α β x 0 j' + y • moveAt L B c i j α β 0 1 j' = V) : q ≠ j' := by
    rintro rfl
    apply vn
    rw [← e',Prod.snd_add,Prod.smul_snd,(u q vq).2,smul_zero,add_zero]
    simpa [(u q vq).2] using (congrArg Prod.snd eq).trans uz
  exact (s.two (h.test.pattern h.sign) vm vp d vq).elim
    (different m vm y em) (different p vp z ep)

end Mettapedia.Combinatorics.WitnessRigidity.Mixed
