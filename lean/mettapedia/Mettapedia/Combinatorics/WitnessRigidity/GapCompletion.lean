import Mettapedia.Combinatorics.WitnessRigidity.CrossReadAccounting

/-!
# The maximal completion charges every tolerated conflict at once
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.RereadGap
open Finset CrossRead CrossMass
open scoped Classical

noncomputable section

variable {I A B J : Type*}
variable {L : Reader I A} {R : Reader I B} {E : A → B → Prop} {edge : I → I → Prop}
variable {p : Bits I → A} {s : Bits I → B} {w m : Bits I → ℝ}
variable {x y z : Bits I} {a : A} {b : B} {g : ℕ}

/-- Both orientations count when the graph is symmetric. -/
def conflicts [Fintype I] (edge : I → I → Prop) (x : Bits I) :=
  univ.filter (fun ij : I × I => edge ij.1 ij.2 ∧ x ij.1 = true ∧ x ij.2 = true)

@[simp] theorem conflict [Fintype I] {i j : I} :
    (i,j) ∈ conflicts edge x ↔ edge i j ∧ x i = true ∧ x j = true := by
  simp [conflicts]

def greatest (L : Reader I A) (R : Reader I B) (a : A) (b : B) : Bits I :=
  fun i => decide (¬ Blocks L a i ∧ ¬ Blocks R b i)

theorem maximal_fits (h : Together L R a b) :
    Fits L a (greatest L R a b) ∧ Fits R b (greatest L R a b) := by
  obtain ⟨v,hv,hw⟩ := h
  constructor
  · intro i hi
    rw [← hv i hi]
    cases he : v i
    · have h : Blocks L a i := ⟨hi,(hv i hi).symm.trans he⟩
      simp [greatest,h]
    · simp [greatest,hv.not_blocked he,hw.not_blocked he]
  · intro i hi
    rw [← hw i hi]
    cases he : v i
    · have h : Blocks R b i := ⟨hi,(hw i hi).symm.trans he⟩
      simp [greatest,h]
    · simp [greatest,hv.not_blocked he,hw.not_blocked he]

variable [Fintype I]

structure Safe (edge : I → I → Prop) (g : ℕ) (L : Reader I A) (R : Reader I B)
    (E : A → B → Prop) : Prop where
  feasible : ∀ ⦃a b⦄, E a b → Together L R a b
  bound : ∀ ⦃a b x⦄, (∃ d, E a d) → (∃ c, E c b) →
    Fits L a x → Fits R b x → (conflicts edge x).card ≤ g

theorem Safe.maximal (h : Safe edge g L R E) (ha : ∃ d, E a d) (hb : ∃ c, E c b)
    (hc : Together L R a b) :
    (conflicts edge (greatest L R a b)).card ≤ g :=
  h.bound ha hb (maximal_fits hc).1 (maximal_fits hc).2

theorem Safe.member (h : Safe edge g L R E) (he : E a b) :
    (conflicts edge (greatest L R a b)).card ≤ g :=
  h.maximal ⟨_,he⟩ ⟨_,he⟩ (h.feasible he)

/-- Density and cylinder pricing only need feasible histories on the support. -/
theorem Safe.slice (h : Safe edge g L R E)
    (hn : ∀ x, 0 ≤ w x) (he : ∀ x, w x ≠ 0 → E (p x) (s x))
    (hf : ∀ x, w x ≠ 0 → Paired L R p s x) :
    Slice (fun _ _ => False) L R E p s w where
  realizable := h.feasible
  legal := by simp
  pos := hn
  active := he
  follow := hf

end

end Mettapedia.Combinatorics.WitnessRigidity.RereadGap
