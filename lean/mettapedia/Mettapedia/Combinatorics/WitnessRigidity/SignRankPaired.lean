import Mettapedia.Combinatorics.WitnessRigidity.SignRankMotion

/-!
# A matched pair has zero mixed vertical coefficient
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.SignRank
open scoped Classical
open Finset Module Cross Cross.Ternary Turn Chord Mettapedia.Combinatorics.WitnessRigidity.NormalSpace Twins Detach
variable {I Y : Type*} [AddCommGroup Y] [Module F Y] [DecidableEq I]
  {d : Y} {L : Word I →ₗ[F] Y} {B : Word I →ₗ[F] Word I →ₗ[F] Y}
  {μ ν : Form Y} {i j : I} {c : Word I}
  {α β : Form Y} {k l : I}
variable [Fintype I]
variable {e b : F}

theorem Triangle.comparison (h : Triangle d L B c i j k μ β e b) (x y z : F) :
    let w := motion i j k e b x y z
    let m := fun a => μ (NormalSpace.change L B c w a)
    parityTest (e*b*β (E B j k)) (e*b*μ (E B j k)) x y z (m i) (m j) (m k) := by
  intro w m
  have ee : e^2 = 1 := (by decide : ∀ a : F, a ≠ 0 → a^2 = 1) _ h.ne
  have bb : b^2 = 1 := (by decide : ∀ a : F, a ≠ 0 → a^2 = 1) _ h.nb
  have a : w i = x := by simp [w,motion,unit,h.link.diff.symm,h.ki.symm]
  have f : w j = e*y := by simp [w,motion,unit,h.link.diff,h.kj.symm]
  have g : w k = b*z := by simp [w,motion,unit,h.ki,h.kj]
  dsimp only [w] at a f g
  obtain ⟨ii,jj⟩ := Mixed.linked h.test h.sign h.link
  have test (t : F) (n : t ≠ 0) :
      readPair t (x*(y+z)) 1 z (m i) +
      readPair t (y*(x+e*b*μ (E B j k)*z)) 1 (e*b*β (E B j k)*z) (m j) +
      readPair t (z*(x+e*b*μ (E B j k)*y)) 0 (x+e*b*β (E B j k)*y) (m k) = 0 := by
    have r := h.cancel x y z n
    dsimp only [localPair] at r
    rw [h.radial,h.radial,h.radial,h.vi,h.vj,h.rest k h.ki h.kj,a,f,g,
      flipSign t _ e _ _ e h.ne,flipSign t _ 0 _ _ b h.nb] at r
    simp only [expansion,NormalSpace.swap B j i,NormalSpace.swap B k i,NormalSpace.swap B k j,
      ii,jj,h.zero,map_zero,h.first,h.second,h.front,h.side,mul_zero,zero_add,add_zero] at r
    dsimp only [m,w]
    convert r using 3
    · congr 1 <;> ring_nf <;> simp [ee,bb]
    · congr 1 <;> ring_nf <;> simp [ee]
    all_goals
      ring_nf
      simp [bb]
  exact Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr (test 1 one_ne_zero),
    beq_iff_eq.mpr (test 2 (by decide))⟩

theorem paired_zero (p : Test d L B) (s : signs c) (l : Link (D L B c) i j) :
    E B i j = 0 := by
  by_contra n
  obtain ⟨k,μ,β,e,b,h⟩ := triangle p s l n
  obtain ⟨a,u,v,t⟩ := linear L B c i j k i e b μ
  obtain ⟨g,f,o,r⟩ := linear L B c i j k j e b μ
  obtain ⟨m,w,q,z⟩ := linear L B c i j k k e b μ
  apply obstruction (e*b*β (E B j k)) (e*b*μ (E B j k)) a u v g f o m w q
  intro x y j'
  simpa only [t,r,z] using h.comparison x y j'

end Mettapedia.Combinatorics.WitnessRigidity.SignRank
