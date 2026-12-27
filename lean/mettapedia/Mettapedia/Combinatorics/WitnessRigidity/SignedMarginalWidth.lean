import Mettapedia.Combinatorics.WitnessRigidity.SignedMarginalCount

/-!
# Optimal summary size with no linearity assumption
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SignedMarginal
open Finset LocalDistribution
open scoped Classical

variable {V A M : Type*} [Fintype V] [DecidableEq V] [Fintype A] [AddCommGroup M]
variable {s t : Finset V} {a b d : V → A} {w : (V → A) → M}

noncomputable section

variable {F : Visible V} {p q : Data V A M}
variable {H : Visible V} {u v : (V → A) → M} {e : V → A}

def encode (F : Visible V) (d : V → A) (w : (V → A) → M) : Index F d → M :=
  fun i => zeta d w i.val

theorem onto (F : Visible V) (d : V → A) :
    Function.Surjective (encode F d : ((V → A) → M) → Index F d → M) := by
  intro f
  let g : (V → A) → M := fun a => if h : F (support d a) then f ⟨a,h⟩ else 0
  obtain ⟨w,hw⟩ := occurs d g
  refine ⟨w,?_⟩
  funext i
  simp [encode,hw,g,i.property]

theorem distinguishes (hf : Lower F) (d : V → A) :
    encode F d u = encode F d v ↔ Realizes F (observe u) v := by
  constructor
  · intro h
    apply (same_iff hf d).mp
    apply moments_injective d
    intro a
    change zeta d _ a = zeta d _ a
    rw [zeta_project,zeta_project]
    split
    · next ha => exact congrFun h ⟨a,ha⟩
    · rfl
  · intro h
    funext a
    exact (h _ a.property _).symm

theorem faithful {P : End V A M} (hp : Section F P) (d : V → A) :
    encode F d u = encode F d v ↔ P u = P v :=
  (distinguishes hp.lower d).trans hp.eq_iff.symm

def Retains (F : Visible V) {X : Type*} (store : ((V → A) → M) → X) :=
  ∀ u v, store u = store v → Realizes F (observe u) v

/-- Every sufficient representation contains an injection of the
complete set of freely specifiable moments, even on nonlinear encodings. -/
theorem embeds {X : Type*} (d : V → A) {store : ((V → A) → M) → X}
    (h : Retains F store) : Nonempty ((Index F d → M) ↪ X) := by
  choose r hr using (onto F d (M := M))
  refine ⟨⟨store ∘ r,?_⟩⟩
  intro f g e
  have he := h (r f) (r g) e
  have hh : encode F d (r f) = encode F d (r g) := by
    funext a
    exact (he _ a.property _).symm
  rwa [hr,hr] at hh

theorem cardinal [Fintype M] {X : Type*} [Fintype X] (d : V → A)
    {store : ((V → A) → M) → X} (h : Retains F store) :
    Fintype.card M ^ width F (Fintype.card A) ≤ Fintype.card X := by
  obtain ⟨e⟩ := embeds d h
  have he := Fintype.card_le_of_injective e e.injective
  rwa [Fintype.card_fun,index_count] at he

theorem minimal [Fintype M] [Nontrivial M] {X : Type*} [Fintype X] (d : V → A)
    {store : ((V → A) → M) → X → M} (h : Retains F store) :
    width F (Fintype.card A) ≤ Fintype.card X := by
  have he := cardinal d h
  rwa [Fintype.card_fun,Nat.pow_le_pow_iff_right Fintype.one_lt_card] at he

end

end Mettapedia.Combinatorics.WitnessRigidity.SignedMarginal
