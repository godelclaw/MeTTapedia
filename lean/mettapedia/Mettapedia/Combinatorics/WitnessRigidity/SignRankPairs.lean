import Mettapedia.Combinatorics.WitnessRigidity.SignRankConverse

/-!
# Classification and exact cost at minimum derivative rank
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.SignRank
open scoped Classical
open Finset Module Cross Cross.Ternary Turn Chord Mettapedia.Combinatorics.WitnessRigidity.NormalSpace Twins Detach
variable {I Y : Type*} [AddCommGroup Y] [Module F Y] [DecidableEq I]
  {d : Y} {L : Word I →ₗ[F] Y} {B : Word I →ₗ[F] Word I →ₗ[F] Y}
  {S : Finset I} {s : I → F} {i j : I}

variable [Fintype I]

theorem flat_iff (i : I) : i ∈ flats B univ ↔ B (upright i) (upright i) = 0 := by
  exact ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr ⟨mem_univ _,h⟩⟩

theorem classification :
    Test d L B ↔
      ∃ (S : Finset I) (s : I → F) (T : Code S →ₗ[F] Y),
        (∀ i ∈ S, s i ≠ 0) ∧ Function.Injective T ∧
        ∀ x, eval d L B x = d + T (encode S s x) := by
  constructor
  · intro p
    exact ⟨flats B univ,representation p⟩
  rintro ⟨S,s,T,h,a,e⟩
  exact converse h a e

theorem count (p : Test d L B) :
    (eval d L B '' {x | legal x}).ncard = 2 ^ (Fintype.card I + (flats B univ).card) :=
  Detach.diagonal p (diagonal p)

theorem sharp (p : Test d L B) :
    2 ^ Fintype.card I ≤ (eval d L B '' {x | legal x}).ncard := by
  rw [count p]
  exact Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)

/-- The minimum-rank case, in the coordinates of the ternary separation problem. -/
theorem ternary (m r : ℕ) :
    let K := ZMod 3
    let V := Fin m → K × K
    let Y := Fin r → K
    let good : Set V := {x | ∀ i, x i ≠ (1,2) ∧ x i ≠ (2,1)}
    ∀ (d : Y) (L : V →ₗ[K] Y) (B : V →ₗ[K] V →ₗ[K] Y),
      let P := fun x => d + L x + B x x
      let v : Fin m → V := fun i => Pi.single i (1,-1)
      let S : Finset (Fin m) := univ.filter (fun i => B (v i) (v i) = 0)
      (∀ x ∈ good, ∀ y, y ∉ good → P x ≠ P y) →
      (∀ x, (∀ i, (x i).1 + (x i).2 ≠ 0) →
        finrank K (L + B x + B.flip x).range ≤ m) →
        2 ^ m ≤ (P '' good).ncard ∧ (P '' good).ncard = 2 ^ (m+S.card) ∧ m+S.card ≤ r ∧
        ∃ (s : Fin m → K) (T : Code S →ₗ[K] Y), (∀ i ∈ S, s i ≠ 0) ∧
          Function.Injective T ∧ ∀ x, P x = d + T (encode S s x) := by
  intro K V Y good d L B P v S sep h
  have p : Test d L B := ⟨sep,fun c s => (h c s).trans_eq (Fintype.card_fin m).symm⟩
  have a := sharp p
  have b := count p
  have e := dimension p
  have t : flats B univ = S := by
    ext i
    rw [flat_iff]
    simp [S,v,upright]
  rw [Fintype.card_fin] at a
  rw [Fintype.card_fin,t] at b e
  change _ ≤ finrank F (Fin r → F) at e
  rw [finrank_pi,Fintype.card_fin] at e
  refine ⟨a,b,e,?_⟩
  rw [← t]
  exact representation p

end Mettapedia.Combinatorics.WitnessRigidity.SignRank
