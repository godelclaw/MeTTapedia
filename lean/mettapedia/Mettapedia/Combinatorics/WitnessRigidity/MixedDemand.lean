import Mettapedia.Combinatorics.WitnessRigidity.MixedConstant

/-!
# Two different labels for the outside sites

One displacement at the curved site gives a label with nonzero second
coordinate. When the activation changes, the other label is required.
Neither label depends on the displacement at the flat site.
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

def need (L : Word I →ₗ[F] Y) (B : Word I →ₗ[F] Word I →ₗ[F] Y)
    (c : Word I) (i j : I) (α β ν : Form Y) (x y : F) (t : Label) :=
  ∃ k, k ≠ i ∧ k ≠ j ∧ ν (D L B c k) ≠ 0 ∧ ν (polar B (step i j x y) k) ≠ 0 ∧
    moveAt L B c i j α β x y k = t

theorem pulse_zero (t m l : Label) (v : F) :
    pulseAt t m l 0 v = if v = 0 then 0 else seen t (l+m) + seen t (l-m) := by
  by_cases e : v = 0 <;> simp [e,pulseAt,hitAt,seen]

theorem Frame.labels (h : Frame d L B c i j α β) {ν : Form Y}
    (v : ν (D L B c i) = 0) :
    let b := β (E B i i)
    let w := fun y : F => b * ν (E B i i) + y * ν (E B i j)
    ∃ U V : Label, U ≠ 0 ∧ U.2 = 0 ∧ V.2 ≠ 0 ∧
      (∀ y, w y ≠ 0 → need L B c i j α β ν b y V) ∧
      (∀ y, (w y = 0 ↔ ν (E B i j) ≠ 0) → need L B c i j α β ν b y U) := by
  intro b w
  let p := moveAt L B c i j α β b 0 i
  let q := moveAt L B c i j α β b 0 j
  let U := p + ((1,b) : Label)
  let V := p - ((1,b) : Label)
  have bn : b ≠ 0 := h.read.2.2.1
  have bb : b*b = 1 := (by decide : ∀ a : F, a ≠ 0 → a*a=1) b bn
  have zj := read_zero h.link.rel ν v
  obtain ⟨px,py,_,_⟩ := h.three 0
  have un : U ≠ 0 := fun e => px (congrArg Prod.fst e)
  have uz : U.2 = 0 := by change p.2+b = 0; rw [show p.2 = -b from py,neg_add_cancel]
  have vn : V.2 ≠ 0 := by
    change p.2-b ≠ 0
    rw [show p.2 = -b from py]
    exact (by decide : ∀ x : F, x ≠ 0 → -x-x ≠ 0) _ bn
  have nn : V ≠ 0 := fun e => vn (congrArg Prod.snd e)
  have uv : U ≠ V := fun e => vn (e ▸ uz)
  have enforce (y : F) (t : Label) (n : t ≠ 0)
      (odd : (if w y = 0 then 0 else seen t U + seen t V) +
        (if ν (E B i j) = 0 then 0 else seen t U) ≠ 0) :
      need L B c i j α β ν b y t := by
    apply h.supply ν b y n
    have jlabels : seen t (q+(1,0)) + seen t (q-(1,0)) = seen t U := by
      exact (by decide : ∀ x y : ZMod 2, x+y = 0 → y=x) _ _ (h.comparison 0 t n)
    rw [v,zj,move_linear L B c i j α β b y i,move_linear L B c i j α β b y j,
      h.zero.1,h.zero.2,smul_zero,add_zero,add_zero,show β (E B i i) = b from rfl,bb,
      mul_one,pulse_zero,pulse_zero,jlabels]
    simpa only [mul_eq_zero,bn,false_or] using odd
  refine ⟨U,V,un,uz,vn,?_,?_⟩
  · intro y m
    apply enforce y V nn
    simp [m,seen,uv]
  intro y m
  apply enforce y U un
  by_cases a : ν (E B i j) = 0
  · have l : w y ≠ 0 := fun e => (m.mp e) a
    simp [a,l,seen,uv.symm]
  simp [m.mpr a,a,seen]

end Mettapedia.Combinatorics.WitnessRigidity.Mixed
