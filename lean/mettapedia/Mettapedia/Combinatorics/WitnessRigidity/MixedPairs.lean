import Mettapedia.Combinatorics.WitnessRigidity.MixedResidue

/-!
# Nonzero vertical squares split off at minimum derivative rank

It suffices to test interactions among the sites with zero vertical
square. If the test succeeds, each such site contributes four values
and every other site contributes two.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Mixed
open scoped Classical
open Finset Module Cross Cross.Ternary Turn Chord Mettapedia.Combinatorics.WitnessRigidity.NormalSpace Twins Detach
variable {I Y : Type*} [AddCommGroup Y] [Module F Y] [DecidableEq I]
  {d : Y} {L : Word I →ₗ[F] Y} {B : Word I →ₗ[F] Word I →ₗ[F] Y}
  {μ ν : Form Y} {i j : I} {c : Word I}
  {α β : Form Y} {k l : I}
variable [Fintype I]

theorem linked (p : Test d L B) (s : signs c) (l : Link (D L B c) i j) :
    E B i i = 0 ∧ E B j j = 0 := by
  have n : E B i i = 0 := by
    by_contra v
    exact (Mixed.quiet p v c s).elim l.nz ((p.pattern s).active l)
  exact ⟨n,(equal p s l).symm.trans n⟩

theorem interaction (p : Test d L B) (m : i ≠ j) (g : E B i j ≠ 0) :
    E B i i = 0 ∧ E B j j = 0 := by
  constructor
  · by_contra v
    exact g (isolated p v j m.symm)
  by_contra v
  apply g
  rw [NormalSpace.swap]
  exact isolated p v i m

theorem exact_count (p : Test d L B)
    (test : ∀ i j, i ≠ j → E B i i = 0 → E B j j = 0 → E B i j = 0) :
    (eval d L B '' {x | legal x}).ncard = 2 ^ (Fintype.card I + (flats B univ).card) := by
  apply Detach.diagonal p
  intro i j m
  change E B i j = 0
  by_contra a
  obtain ⟨x,y⟩ := interaction p m.symm a
  exact a (test _ _ m.symm x y)

theorem ternary (m r : ℕ) :
    let K := ZMod 3
    let V := Fin m → K × K
    let Y := Fin r → K
    let good : Set V := {x | ∀ i, x i ≠ (1,2) ∧ x i ≠ (2,1)}
    ∀ (d : Y) (L : V →ₗ[K] Y) (B : V →ₗ[K] V →ₗ[K] Y),
      let P := fun x => d + L x + B x x
      let v : Fin m → V := fun i => Pi.single i (1,-1)
      let S : Finset (Fin m) := univ.filter (fun i => B (v i) (v i) = 0)
      let R := P '' {x | x ∈ good ∧ ∀ i ∉ S, x i = 0}
      (∀ x ∈ good, ∀ y, y ∉ good → P x ≠ P y) →
      (∀ x, (∀ i, (x i).1 + (x i).2 ≠ 0) →
        finrank K (L + B x + B.flip x).range ≤ m) →
        (P '' good).ncard = 2 ^ (m - S.card) * R.ncard ∧
        (∀ i j, i ≠ j → B (v i) (v j) + B (v j) (v i) ≠ 0 → i ∈ S ∧ j ∈ S) ∧
        ((∀ i ∈ S, ∀ j ∈ S, i ≠ j → B (v i) (v j) + B (v j) (v i) = 0) →
          (P '' good).ncard = 2 ^ (m + S.card)) := by
  intro K V Y good d L B P v S R sep h
  have p : Test d L B := ⟨sep,fun c s => (h c s).trans_eq (Fintype.card_fin m).symm⟩
  have zero (i) : i ∈ S ↔ E B i i = 0 := by
    have e : E B i i = -B (v i) (v i) := twice _
    rw [e,neg_eq_zero]
    simp [S]
  have z (i) : i ∈ S ↔ Detach.square B i = 0 := by
    simp [S,v,Detach.square,upright]
  refine ⟨?_,?_,?_⟩
  · have q : ∀ i ∈ Sᶜ, quietAt L B i :=
      fun i a => Mixed.quiet p (mt (zero i).mpr (mem_compl.mp a))
    have no : flats B Sᶜ = ∅ := by
      ext i
      simp [flats,← z]
    have e := many p.sep Sᶜ q
    rw [no,card_empty,add_zero,card_compl,Fintype.card_fin] at e
    simp only [Detach.values,mem_compl] at e
    exact e
  · intro i j n a
    exact (interaction p n a).imp (zero i).mpr (zero j).mpr
  intro u
  have t := Mixed.exact_count p (fun i j n a b => u i ((zero i).mpr a) j ((zero j).mpr b) n)
  have f : flats B univ = S := by ext i; simp [flats,← z]
  rw [f,Fintype.card_fin] at t
  exact t

end Mettapedia.Combinatorics.WitnessRigidity.Mixed
