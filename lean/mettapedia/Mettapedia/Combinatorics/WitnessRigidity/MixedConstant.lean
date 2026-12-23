import Mettapedia.Combinatorics.WitnessRigidity.MixedDisplacement

/-!
# The radial labels seen at the two shifts are constant along the flat site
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

def seen (t l : Label) : ZMod 2 := if l = t then 1 else 0

def three (b : F) (p q : Label) (t : Label) :=
  seen t (p + (1,b)) + (seen t (q + (1,0)) + seen t (q - (1,0)))

set_option maxHeartbeats 1200000 in
theorem triple : ∀ (b : F) (p q : Label),
    (∀ t : Label, t ≠ 0 → three b p q t = 0) →
      p.1 + 1 ≠ 0 ∧ p.2 = -b ∧ q.1 ≠ 0 ∧ q.2 = 0 := by
  decide +kernel

theorem Frame.comparison (h : Frame d L B c i j α β) (y : F) :
    let b := β (E B i i)
    let p := moveAt L B c i j α β b y i
    let q := moveAt L B c i j α β b y j
    ∀ t : Label, t ≠ 0 → Mixed.three b p q t = 0 := by
  intro b p q
  have bn : b ≠ 0 := h.read.2.2.1
  have bb : b*b = 1 := (by decide : ∀ a : F, a ≠ 0 → a*a=1) b bn
  have e : β (D L B c j) ≠ 0 := read_ne h.link.rel β (by rw [h.v];decide)
  intro t n
  by_contra z
  have yb : β (E B i j) = 0 := h.read.2.2.2
  obtain ⟨l,a,r,d,_,_⟩ := h.supply β b y n (by
    change pulseAt t (1,b*(b*b)) p _ (b*b+y*_) + pulseAt t (1,0) q _ _ ≠ 0
    rw [bb,mul_one,h.v,yb,mul_zero,add_zero,mul_zero]
    simpa [pulseAt,hitAt,Mixed.three,seen,e,show (1:F)+1 ≠ 0 by decide] using z)
  exact d (h.bv l a r)

theorem Frame.three (h : Frame d L B c i j α β) (y : F) :
    let b := β (E B i i)
    let p := moveAt L B c i j α β b y i
    let q := moveAt L B c i j α β b y j
    p.1 + 1 ≠ 0 ∧ p.2 = -b ∧ q.1 ≠ 0 ∧ q.2 = 0 :=
  triple _ _ _ (h.comparison y)

theorem horizontal_zero {v z : Label} (x : F)
    (n : ∀ y : F, (v + y • z).1 + x ≠ 0)
    (m : ∀ y : F, (v + y • z).2 = v.2) : z = 0 := by
  have f : z.1 = 0 := by
    by_contra q
    apply n (-(v.1+x)/z.1)
    rw [Prod.fst_add,Prod.smul_fst,smul_eq_mul,div_mul_cancel₀ _ q]
    abel
  have g : z.2 = 0 := by simpa using m 1
  exact Prod.ext f g

theorem Frame.zero (h : Frame d L B c i j α β) :
    moveAt L B c i j α β 0 1 i = 0 ∧ moveAt L B c i j α β 0 1 j = 0 := by
  let b := β (E B i i)
  have f (y : F) (k : I) := move_linear L B c i j α β b y k
  constructor
  · apply horizontal_zero (v := moveAt L B c i j α β b 0 i) 1
    · intro y
      rw [← f]
      exact (h.three y).1
    intro y
    rw [← f]
    exact (h.three y).2.1.trans (h.three 0).2.1.symm
  apply horizontal_zero (v := moveAt L B c i j α β b 0 j) 0
  · intro y
    rw [← f,add_zero]
    exact (h.three y).2.2.1
  intro y
  rw [← f]
  exact (h.three y).2.2.2.trans (h.three 0).2.2.2.symm

end Mettapedia.Combinatorics.WitnessRigidity.Mixed
