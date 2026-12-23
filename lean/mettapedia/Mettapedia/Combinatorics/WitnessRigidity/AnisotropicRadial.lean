import Mettapedia.Combinatorics.WitnessRigidity.AnisotropicChart

/-!
# Anisotropy places the common square in the radial span
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Anisotropic
open scoped Classical
open Finset Module Cross Cross.Ternary Turn Chord NormalSpace Twins
variable {I Y : Type*} [AddCommGroup Y] [Module F Y] [DecidableEq I]
  {d : Y} {L : Word I →ₗ[F] Y} {B : Word I →ₗ[F] Word I →ₗ[F] Y}
  {μ ν : Form Y} {i j : I} {c : Word I} {e : F} {α β : Form Y}

variable [Fintype I] (h : Chart d L B c i j e α β)
include h

theorem Chart.contra (h₁ : ∀ f : Form Y, RSpace L B c ≤ f.ker ∨ VSpace L B c ≤ f.ker →
    (shape B i j e f).1 + (shape B i j e f).2.2 = 0) : False := by
  apply h.reg
  apply vanish h.test h.signs
  intro f k
  rw [map_add,map_smul,smul_eq_mul]
  exact h₁ f k

theorem Chart.zero : shape B i j e α = 0 ∧ shape B i j e β = 0 := by
  by_contra! n
  apply h.contra
  intro f k
  exact aligned _ _ (h.bal α) (h.bal β) h.passes (not_and_or.mp (by tauto))
    _ (k.imp (h.onR f) (h.onV f) |>.symm)

theorem Chart.member : E B i i ∈ RSpace L B c := by
  by_contra n
  obtain ⟨f,nf,k⟩ := Submodule.exists_le_ker_of_notMem n
  have g := h.onR f k
  rw [h.zero.1,h.zero.2] at g
  exact nf (Anisotropic.radial _ g)

theorem Chart.equal (f : Form Y) (k : VSpace L B c ≤ f.ker) :
    f (E B i i) = e * f (E B i j) := by
  by_contra n
  have use (g : Form Y) (p : VSpace L B c ≤ g.ker) : side 0 0 (shape B i j e g) := by
    simpa only [h.zero.1,h.zero.2] using h.onV g p
  apply h.contra
  intro g kg
  apply forced _ (use f k) n
  rcases kg with kg|kg
  · have u := h.onR g kg
    rw [h.zero.1,h.zero.2] at u
    have dn : f (D L B c i) = 0 := k (vmem L B c i)
    have v := h.pair (μ := g) (fun l _ _ => kg (rmem L B c l))
      (h.t.add (fun l _ _ => k (vmem L B c l) : focused (D L B c) i j f))
      (show g (A L B c i) = 0 from kg (rmem L B c i))
      (show (β+f) (D L B c i) = 1 by simp [h.w,dn])
    rw [map_add,h.zero.2,zero_add] at v
    exact Or.inr ⟨u,v⟩
  apply Or.inl
  rw [← map_add]
  refine ⟨use g kg,use _ ?_⟩
  intro x hx
  change (f+g) x = 0
  simp [show f x = 0 from k hx,show g x = 0 from kg hx]

end Mettapedia.Combinatorics.WitnessRigidity.Anisotropic
