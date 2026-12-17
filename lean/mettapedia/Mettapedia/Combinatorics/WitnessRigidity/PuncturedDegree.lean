import Mettapedia.Combinatorics.WitnessRigidity.PuncturedReadings

/-!
# Degree of an indicator under affine changes of coordinates

A collection of coordinate cubes meets at the deleted origin.
With at least three directions in one block, the exact degree of any
affinely equivalent Boolean realization is determined by the
characteristic and the parity of the direction multiplicities.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Petals

variable {ι K : Type*} [DecidableEq ι] [Field K]
  {P : Finset (Finset ι)} {A C R T x : Finset ι} {i : ι} {m : ℕ}
  {w : Finset ι → K}
variable {J : Type*} [Fintype ι] [Fintype J] [DecidableEq J]
  {h : J → Finset ι → K} {y : Finset J}
variable {f : Finset J → K} {q : Finset J → Finset ι} [DecidableEq K]

structure Chart (P : Finset (Finset ι)) (f : Finset J → K)
    (q : Finset J → Finset ι) (h : J → Finset ι → K) : Prop where
  separate : Separate P
  positive : ∀ A ∈ P, A.Nonempty
  large : ∃ A ∈ P, 3 ≤ A.card
  unit : ∀ y, f y ≠ 0 → f y = 1
  forward : AffineOnSupport f q
  exact_image : ∀ x, Member P x ↔ ∃ y, f y ≠ 0 ∧ q y = x
  affine : ∀ j, LinearForm (h j)
  decode : ∀ y, f y ≠ 0 → ∀ j, bit K j y = h j (q y)

def recover (h : J → Finset ι → K) (x : Finset ι) :=
  univ.filter fun j => h j x = 1

omit [DecidableEq K] [DecidableEq J] [Fintype J] in
theorem same_support (f : Finset J → K) (y : Finset J) :
    twist f y ≠ 0 ↔ f y ≠ 0 := by simp [twist]

omit [Fintype ι] in
theorem Chart.inverse (a : Chart P f q h) (y) (u : twist f y ≠ 0) :
    recover h (q y) = y := by
  ext j
  simp [recover,← a.decode y ((same_support ..).mp u) j,bit]

omit [Fintype ι] in
theorem Chart.transport (a : Chart P f q h) :
    transfer q (twist f) = join P (sign h) := by
  funext x
  by_cases v : Member P x
  · rw [join_on a.separate v]
    obtain ⟨y,u,rfl⟩ := (a.exact_image x).mp v
    rw [transfer_hit (inverse_injOn a.inverse) ((same_support ..).mpr u),twist,a.unit y u,
      mul_one,sign_value (a.decode y u)]
  rw [join_off v]
  exact transfer_zero fun y u e => v ((a.exact_image x).mpr ⟨y,(same_support ..).mp u,e⟩)

theorem Chart.order (a : Chart P f q h) :
    Vanishes (twist f) m ↔ Vanishes (join P (sign h)) m := by
  rw [← a.transport]
  refine ⟨fun v => v.transfer_on (a.forward.mono (fun _ u => (same_support ..).mp u)),?_⟩
  have inv : AffineOnSupport (transfer q (twist f)) (recover h) := by
    intro j
    refine ⟨_,a.affine j,?_⟩
    intro x e
    obtain ⟨y,u,rfl⟩ := (transfer_ne (inverse_injOn a.inverse) x).mp e
    rw [a.inverse y u,a.decode y ((same_support ..).mp u)]
  intro v
  have z := v.transfer_on inv
  rwa [transfer_inverse a.inverse] at z

omit [DecidableEq K] [Fintype J] in
theorem Chart.boolean (a : Chart P f q h) (A) (s : A ∈ P) (j) (x) (u : x ⊆ A) :
    h j x = 0 ∨ h j x = 1 := by
  have b (B) (v : B ∈ P) (x) (t : x ⊆ B) (n : x.Nonempty) : h j x = 0 ∨ h j x = 1 := by
    obtain ⟨y,d,rfl⟩ := (a.exact_image x).mp ⟨n,B,v,t⟩
    rw [← a.decode y d]
    exact bit_eq_zero_or_one ..
  rcases eq_empty_or_nonempty x with rfl|n
  · obtain ⟨B,v,big⟩ := a.large
    exact extend_bit big (a.affine _) (b B v)
  exact b _ s _ u n


theorem Chart.edges (a : Chart P f q h) : ∀ A ∈ P, Steps A (active h) (sign h) :=
  fun A s => sign_steps a.affine (a.boolean A s)

omit [DecidableEq K] in
theorem Chart.origin (a : Chart P f q h) : sign h ∅ ≠ 0 := by
  obtain ⟨A,s,_⟩ := a.large
  exact sign_nonzero (fun j => a.boolean A s j ∅ (empty_subset _))

/-- The full degree term vanishes exactly under this scalar equality. -/
theorem Chart.first (a : Chart P f q h) :
    Vanishes (twist f) 1 ↔
      (∑ A ∈ P, if Disjoint A (active h) then (2:K)^A.card else 0) = P.card := by
  rw [a.order]
  exact first_iff P a.edges a.origin

/-- Beyond the first moment only the characteristic and active counts matter. -/
theorem Chart.higher (a : Chart P f q h) (odd : (2:K) ≠ 0)
    (two : 2 ≤ m) :
    Vanishes (twist f) m ↔ (P.card : K) = 0 ∧ ∀ A ∈ P, m ≤ (A ∩ active h).card := by
  rw [a.order]
  exact order_iff a.separate a.positive
    a.edges a.origin odd two

theorem Chart.penalty (a : Chart P f q h) (odd : (2:K) ≠ 0)
    (nz : (P.card : K) ≠ 0) (deg : DegreeLE f m) : Fintype.card J ≤ m + 1 := by
  by_contra! lt
  exact nz (((a.higher odd (by omega : 2 ≤ Fintype.card J - m)).mp
    (degree_iff.mp deg)).1)

theorem Chart.two_cubes (a : Chart P f q h) (odd : (2:K) ≠ 0) (t : P.card = 2)
    (deg : DegreeLE f m) : Fintype.card J ≤ m + 1 :=
  a.penalty odd (by simpa [t] using odd) deg

/-- A low-degree selector exposing these blocks already obstructs low degree
of the original predicate. The selector need only work on its support. -/
theorem Chart.section_penalty {u : Finset J → K} {c : ℕ}
    (a : Chart P (fun y => f y * u y) q h) (odd : (2:K) ≠ 0)
    (nz : (P.card : K) ≠ 0) (select : Cost u c) (deg : DegreeLE f m) :
    Fintype.card J ≤ m + c + 1 := by
  apply a.penalty odd nz
  rw [degree_iff,Nat.sub_add_eq]
  have z := select _ _ (degree_iff.mp deg)
  unfold twist
  simpa only [twist,mul_assoc] using z

end Petals

end Mettapedia.Combinatorics.WitnessRigidity
