import Mettapedia.Combinatorics.WitnessRigidity.BooleanSliceGap
import Mathlib.Data.ZMod.Basic

/-!
# What an algebraic refutation can say about a Boolean equation
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BooleanSlice
open Finset MvPolynomial
open scoped Classical

variable {V : Type*} {R : Type*} [CommRing R]

noncomputable section

variable {S T U : Set (MvPolynomial V R)} {f g : MvPolynomial V R} {n m k : ℕ}

variable [DecidableEq V] {t u : Finset V}

open SignedMarginal

variable [Fintype V] {F : Visible V}

open Equiv

variable {P : MvPolynomial (V × V) R} {A : Visible (V × V)}

variable {I W : Type*}

def plug (a : I → MvPolynomial W R) :=
  eval₂Hom C (Sum.elim (X : W → MvPolynomial W R) a)

/-- The polynomial may be nonlinear in all the placeholder variables.
Any Boolean axioms used belong to the same list of equations. -/
def Refutes (a : I → MvPolynomial W R) :=
  ∃ q, plug (fun _ : I => (0 : MvPolynomial W R)) q = 0 ∧ plug a q = 1

theorem root_excludes [Nontrivial R] {a : I → MvPolynomial W R} (x : W → R)
    (hx : ∀ i, eval x (a i) = 0) : ¬ Refutes a := by
  rintro ⟨q,h₀,h₁⟩
  have he : (eval x).comp (plug a) =
      (eval x).comp (plug (fun _ : I => (0 : MvPolynomial W R))) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply,plug,eval₂Hom_C]
    rintro (v|i) <;> simp [plug,hx]
  have hh := DFunLike.congr_fun he q
  rw [RingHom.comp_apply,RingHom.comp_apply,h₀,h₁,map_one,map_zero] at hh
  exact one_ne_zero hh

abbrev Two := ZMod 2

theorem two_values (a : Two) : a = 0 ∨ a = 1 := by revert a; decide

theorem different {a b : Two} (h : a ≠ b) : a = 1-b := by
  revert a b
  decide

theorem both {f : MvPolynomial V Two} (h : Multi f) (hn : ¬ Cost f 1) (b : Two) :
    ∃ s, eval (point Two s) f = b := by
  by_contra! hne
  have hc : Multi (C (1-b) : MvPolynomial V Two) := fun i => by rw [degreeOf_C]; omega
  have he := unique h hc (fun s => (different (hne s)).trans (eval_C _).symm)
  exact hn (he.symm ▸ (Gate.const _).make)

def Encodes (a : I → MvPolynomial W Two) (f : MvPolynomial V Two) (b : Two) :=
  ∀ s, eval (point Two s) f = b → ∃ x : W → Two, ∀ i, eval x (a i) = 0

theorem no_refutation {f : MvPolynomial V Two} (h : Multi f) (hn : ¬ Cost f 1)
    {b : Two} {a : I → MvPolynomial W Two} (he : Encodes a f b) : ¬ Refutes a := by
  obtain ⟨s,hs⟩ := both h hn b
  obtain ⟨x,hx⟩ := he s hs
  exact root_excludes x hx

omit [Fintype V] in
theorem reciprocal {f g : MvPolynomial V Two}
    (h : ∀ s, eval (point Two s) (f*g) = 1) : Functional g 1 := by
  refine ⟨1,Make.one _,?_⟩
  intro s
  rw [map_one]
  rcases two_values (eval (point Two s) g) with hz | ho
  · have hh := h s
    rw [map_mul,hz,mul_zero] at hh
    exact (zero_ne_one hh).elim
  exact ho.symm

end

end Mettapedia.Combinatorics.WitnessRigidity.BooleanSlice
