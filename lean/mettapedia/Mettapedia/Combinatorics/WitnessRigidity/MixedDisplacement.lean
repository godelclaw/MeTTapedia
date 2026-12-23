import Mettapedia.Combinatorics.WitnessRigidity.MixedLabels

/-!
# The three visible terms of the mixed comparison

Use the square reading as the displacement at the curved site. Exactly
one of its two vertical readings vanishes. Both vertical readings of
the other site stay nonzero.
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

def act (α β : Form Y) : Y →ₗ[F] Label := α.prod β

def step (i j : I) (x y : F) : I → F := stepPair i j 1 x y

def moveAt (L : Word I →ₗ[F] Y) (B : Word I →ₗ[F] Word I →ₗ[F] Y)
    (c : Word I) (i j : I) (α β : Form Y) (x y : F) (k : I) :=
  act α β (change L B c (step i j x y) k)

omit [Fintype I] in
theorem move_linear (L : Word I →ₗ[F] Y) (B : Word I →ₗ[F] Word I →ₗ[F] Y)
    (c : Word I) (i j : I) (α β : Form Y) (x y : F) (k : I) :
    moveAt L B c i j α β x y k = moveAt L B c i j α β x 0 k +
      y • moveAt L B c i j α β 0 1 k := by
  obtain ⟨p,q,h⟩ := slope L B c i j k 1 α
  obtain ⟨u,v,e⟩ := slope L B c i j k 1 β
  ext <;> simp [moveAt,act,step,h,e]

theorem Frame.first_pulse (h : Frame d L B c i j α β) (ν : Form Y) (x y : F) (t : Label) :
    pulseOf L B c (act α β) ν (step i j x y) t i =
      pulseAt t (1,x*(x*β (E B i i))) (moveAt L B c i j α β x y i) (ν (D L B c i))
        (x*ν (E B i i) + y*ν (E B i j)) := by
  have xi : step i j x y i = x := by simp [step,stepPair,unit,h.link.diff.symm]
  rw [pulseOf,xi]
  have z : act α β (A L B c i) + x • act α β (polar B (step i j x y) i) =
      (1,x*(x*β (E B i i))) := by
    obtain ⟨a,b,_,g⟩ := h.read
    ext <;> simp [act,step,step_polar,NormalSpace.swap B j i,h.a,h.u,a,b,g]
  rw [z]
  simp only [moveAt,step,step_polar,one_mul,NormalSpace.swap B j i]

theorem Frame.second_pulse (h : Frame d L B c i j α β) (ν : Form Y) (x y : F) (t : Label) :
    pulseOf L B c (act α β) ν (step i j x y) t j =
      pulseAt t (1,0) (moveAt L B c i j α β x y j) (ν (D L B c j)) (x*ν (E B i j)) := by
  have yj : step i j x y j = y := by simp [step,stepPair,unit,h.link.diff]
  rw [pulseOf,yj]
  have z : act α β (A L B c j) + y • act α β (polar B (step i j x y) j) = (1,0) := by
    obtain ⟨_,b,_,g⟩ := h.read
    ext <;> simp [act,step,step_polar,h.second,← (h.test.pattern h.sign).same h.link,h.a,h.u,b,g]
  rw [z]
  simp only [moveAt,step,step_polar,h.second,map_zero,mul_zero,add_zero]

theorem Frame.supply (h : Frame d L B c i j α β) (ν : Form Y)
    (x y : F) {t : Label} (n : t ≠ 0)
    (odd : pulseAt t (1,x*(x*β (E B i i))) (moveAt L B c i j α β x y i) (ν (D L B c i))
        (x*ν (E B i i) + y*ν (E B i j)) +
      pulseAt t (1,0) (moveAt L B c i j α β x y j) (ν (D L B c j)) (x*ν (E B i j)) ≠ 0) :
    ∃ k, k ≠ i ∧ k ≠ j ∧ ν (D L B c k) ≠ 0 ∧ ν (polar B (step i j x y) k) ≠ 0 ∧
      moveAt L B c i j α β x y k = t := by
  apply outsider h.test h.sign h.link.diff.symm (act α β) ν (step i j x y)
  · intro l a b
    ext <;> simp [act,h.ar l a b,h.br l a b]
  · intro l a b
    simp [step,stepPair,unit,a,b]
  · exact n
  rwa [h.first_pulse,h.second_pulse]

end Mettapedia.Combinatorics.WitnessRigidity.Mixed
