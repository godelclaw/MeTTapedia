import Mettapedia.Combinatorics.WitnessRigidity.ChordMarks

/-!
# Classification of all minimum-dimensional quadratic separators
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Chord
open scoped Classical
open Finset Module Cross Cross.Ternary Turn
variable {I J : Type*} [DecidableEq I] {B : Word I →ₗ[F] Word I →ₗ[F] (J → F)}
  {d : J → F} {i j : I}

variable [Fintype I] [Fintype J] [DecidableEq J] {L : Word I →ₗ[F] (J → F)}

theorem structure_of (small : Fintype.card J ≤ Fintype.card I)
    (sep : ∀ x, legal x → ∀ y, ¬legal y → eval d L B x ≠ eval d L B y) :
    Fintype.card J = Fintype.card I ∧ L = 0 ∧ LinearIndependent F (square B) ∧
    (∀ i j, i ≠ j → ∀ a b, crossTerm B (axis i a) (axis j b) = 0) ∧
    ∃ t, Normal (eval d L B) d (square B) t := by
  obtain ⟨eq,rfl,_⟩ := Trace.rigidity d L B small sep
  have p : Test d 0 B := ⟨sep,fun c _ => (Submodule.finrank_le _).trans
    (by rw [finrank_pi];exact small)⟩
  obtain ⟨t,z⟩ := shear small p
  have h : Split B t := ⟨z⟩
  exact ⟨eq,rfl,h.independent p,p.rigidity.mp (h.diagonal p),t,h.normal p⟩

theorem classification (small : Fintype.card J ≤ Fintype.card I) :
    (∀ x, legal x → ∀ y, ¬legal y → eval d L B x ≠ eval d L B y) ↔
      ∃ (w : I → J → F) (t : I → F), LinearIndependent F w ∧ Normal (eval d L B) d w t := by
  constructor
  · intro s
    obtain ⟨_,_,a,_,t,n⟩ := structure_of small s
    exact ⟨_,t,a,n⟩
  rintro ⟨w,t,a,n⟩
  exact n.separates a

theorem cardinality (small : Fintype.card J ≤ Fintype.card I)
    (sep : ∀ x, legal x → ∀ y, ¬legal y → eval d L B x ≠ eval d L B y) :
    (eval d L B '' {x | legal x}).ncard = 2 ^ Fintype.card I := by
  obtain ⟨_,_,h,n⟩ := (classification small).mp sep
  exact n.exact h

theorem ternary (m r : ℕ) (small : r ≤ m) :
    let K := ZMod 3
    let V := Fin m → K × K
    let Y := Fin r → K
    let good : Set V := {x | ∀ i, x i ≠ (1,2) ∧ x i ≠ (2,1)}
    ∀ (b : Y) (L : V →ₗ[K] Y) (B : V →ₗ[K] V →ₗ[K] Y),
      let P : V → Y := fun x => b + L x + B x x
      (∀ x ∈ good, ∀ y, y ∉ good → P x ≠ P y) →
        r = m ∧ L = 0 ∧ Set.ncard (P '' good) = 2 ^ m ∧
        ∃ (w : Fin m → Y) (t : Fin m → K), LinearIndependent K w ∧
          ∀ x, P x = b + ∑ i, (((x i).1 - t i * ((x i).1 + (x i).2))^2 -
            ((x i).1 + (x i).2)^2) • w i := by
  intro K V Y good b L B P h
  have s : Fintype.card (Fin r) ≤ Fintype.card (Fin m) := by simpa
  obtain ⟨e,z,a,_,t,n⟩ := structure_of s h
  have cnt := n.exact a
  rw [Fintype.card_fin] at cnt
  exact ⟨by simpa using e,z,cnt,_,t,a,n⟩

end Mettapedia.Combinatorics.WitnessRigidity.Chord
