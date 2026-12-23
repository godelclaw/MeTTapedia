import Mettapedia.Combinatorics.WitnessRigidity.SignRankThird

/-!
# Normalizing two linear readings and three vertical directions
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

structure Triangle (d : Y) (L : Word I →ₗ[F] Y) (B : Word I →ₗ[F] Word I →ₗ[F] Y)
    (c : Word I) (i j k : I) (μ β : Form Y) (e b : F) : Prop where
  test : Test d L B
  sign : signs c
  link : Link (D L B c) i j
  ki : k ≠ i
  kj : k ≠ j
  ne : e ≠ 0
  nb : b ≠ 0
  radial : ∀ a, μ (A L B c a) = 0
  vi : β (D L B c i) = 1
  vj : β (D L B c j) = e
  rest : focused (D L B c) i j β
  front : β (E B i j) = 0
  side : β (E B i k) = b
  first : μ (E B i j) = e
  second : μ (E B i k) = b

theorem triangle (p : Test d L B) (s : signs c) (l : Link (D L B c) i j)
    (n : E B i j ≠ 0) : ∃ k μ β e b, Triangle d L B c i j k μ β e b := by
  obtain ⟨β,a,v,r,z⟩ := anchors p s l 0 1
  have y (k : I) : β (A L B c k) = 0 := by
    by_cases h : k = i
    · exact h ▸ a
    by_cases u : k = j
    · rw [u,← (p.pattern s).same l,a]
    exact r k h u
  have q := origin p s l y v z
  obtain ⟨k,ki,kj,nb⟩ := third_site p s l n v z q
  obtain ⟨e,ne,o⟩ := l.rel
  have m : E B i j ∉ RSpace L B c := fun x =>
    n (Submodule.disjoint_def.mp (NormalSpace.disjoint p s) _ x (vertical p s l))
  obtain ⟨f,t,h⟩ := Submodule.exists_le_ker_of_notMem m
  let g := (e / f (E B i j)) • f
  have one : g (E B i j) = e := by simp [g,div_mul_cancel₀ _ t]
  let b := β (E B i k)
  let μ := g + ((b-g (E B i k))/b) • β
  refine ⟨k,μ,β,e,b,p,s,l,ki,kj,ne,nb,?_,v,?_,z,q,rfl,?_,?_⟩
  · intro j
    have u : f (A L B c j) = 0 := h (rmem L B c j)
    simp [μ,g,u,y]
  · simp [o,v]
  · simp [μ,q,one]
  · change g (E B i k) + ((b-g (E B i k))/b)*b = b
    rw [div_mul_cancel₀ _ nb,add_sub_cancel]

end Mettapedia.Combinatorics.WitnessRigidity.SignRank
