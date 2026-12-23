import Mettapedia.Combinatorics.WitnessRigidity.AnisotropicThree

/-!
# Every matched pair forces a vertical zero on at most two sites
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Anisotropic
open scoped Classical
open Finset Module Cross Cross.Ternary Turn Chord NormalSpace Twins
variable {I Y : Type*} [AddCommGroup Y] [Module F Y] [DecidableEq I]
  {d : Y} {L : Word I →ₗ[F] Y} {B : Word I →ₗ[F] Word I →ₗ[F] Y}
  {μ ν : Form Y} {i j : I} {c : Word I} {e : F} {α β : Form Y}

variable [Fintype I]

theorem no_witness {k : I} (h : Chart d L B c i j e α β)
    (g : Witness L B c i j k μ) : False := by
  apply impossible (β (E B i k)) (e*β (E B j k))
  intro y
  have t := activity y _ _ _ _ _ _ g.active (evaluate h g y 0) (evaluate h g y 1)
  simp only [zero_smul,add_zero,step_polar,one_mul] at t
  rwa [mul_comm e y,mul_assoc] at t

theorem exclude (r : Regular B) (p : Test d L B) (s : signs c) (l : Link (D L B c) i j) :
    False := by
  obtain ⟨e,α,β,h⟩ := chart r p s l
  obtain ⟨k,μ,g⟩ := witness r h
  exact no_witness h g

theorem independence (r : Regular B) (p : Test d L B) :
    LinearIndependent F (Chord.square B) := by
  apply Twins.basis p
  · intro k
    simpa [E,diagonal_value] using r.nz k
  intro x s i
  by_contra! h
  obtain ⟨j,l⟩ := (p.pattern s).match_of_both i h.1 h.2
  exact exclude r p s l

theorem iff_independent (p : Test d L B) :
    Regular B ↔ LinearIndependent F (Chord.square B) := by
  refine ⟨fun r => independence r p,fun h => ⟨?_,?_⟩⟩
  · intro i
    simpa [E,diagonal_value] using h.ne_zero i
  intro i j n e
  simp only [E,diagonal_value,neg_inj] at e
  exact (n (h.injective e)).elim

theorem vertical (p : Test d L B) (l : ∀ i, L (upright i) = 0) : Regular B := by
  have z : legal (0 : Word I) := by intro i; change ((0,0) : F × F) ≠ _ ∧ ((0,0) : F × F) ≠ _; decide
  have illegal (w : Word I) (i : I) (t : w i = (1,-1)) : ¬legal w := by
    intro g
    apply (g i).1
    rw [t]
    decide
  constructor
  · intro i h
    have q : B (upright i) (upright i) = 0 := no_two h
    exact p.sep _ z _ (illegal (upright i) i (by simp [upright])) (by simp [eval,l,q])
  intro i j n a t nt v
  have e : B (upright i) (upright i) = B (upright j) (upright j) := by
    simpa [E,diagonal_value,Chord.square] using a
  let w := upright i + t • upright j
  have k : ¬legal w := illegal _ i (by simp [w,upright,n])
  apply p.sep _ z _ k
  have t2 : t*t = 1 := (by decide : ∀ t : F, t ≠ 0 → t*t = 1) t nt
  have f : B w w = 0 := by
    simp only [w,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_add,smul_smul,t2,one_smul,e]
    simp only [E,crossTerm,smul_add,e] at v
    linear_combination (norm := abel) v
  simp [eval,f,show L w = 0 by simp [w,l]]

end Mettapedia.Combinatorics.WitnessRigidity.Anisotropic
