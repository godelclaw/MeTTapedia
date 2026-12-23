import Mettapedia.Combinatorics.WitnessRigidity.MomentLiftEquivalence

/-!
# Attainable disparities at specified reading and width budgets
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.MomentLift
open Finset Mettapedia.Combinatorics.WitnessRigidity.JointTest
  Mettapedia.Combinatorics.WitnessRigidity.ObservationLaw
open scoped Classical
open InspectionLift MomentPrice CompletionMoment
variable {X Y : Type*} [Fintype X] [Fintype Y]
variable {p : X → ℝ} {q : Y → ℝ} {f : X → ℕ} {g : Y → ℕ}
variable {s : Finset ℕ} {m k n r : ℕ} {u : ℕ → ℝ} {d : ℝ}
def Supported (s : Finset ℕ) (p : X → ℝ) (f : X → ℕ) :=
  ∀ x, 0 < p x → f x ∈ s

theorem absent (hp : Law p) (h : Supported s p f) {i : ℕ} (hi : i ∉ s) : mass p f i = 0 := by
  refine sum_eq_zero fun x _ => ?_
  rcases (hp.nn x).eq_or_lt with he|he
  · simp [← he]
  have hn : f x ≠ i := fun hh => hi (hh ▸ h x he)
  simp [hn]

theorem within (hp : Law p) (hq : Law q)
    (hf : Supported s p f) (hg : Supported s q g) : Within s p q f g := by
  intro i hi
  by_contra hn
  exact hi ((absent hp hf hn).trans (absent hq hg hn).symm)

def Attains (m k : ℕ) (s : Finset ℕ) (u : ℕ → ℝ) (n r : ℕ) (d : ℝ) :=
  ∃ (I X Y : Type) (_ : Fintype I) (_ : DecidableEq I) (_ : Fintype X) (_ : Fintype Y)
    (A : I → Type) (p : X → ℝ) (q : Y → ℝ) (f : X → ∀ i, A i) (g : Y → ∀ i, A i)
    (t : (∀ i, A i) → Fin m → Finset I) (V : (∀ i, A i) → Fin m → Prop),
    Law p ∧ Law q ∧ Deletions p q f g ∧ Local t (unit V) ∧
    ¬ Exposes p q f g t (unit V) k ∧ Supported s p (weak V ∘ f) ∧
    Supported s q (weak V ∘ g) ∧ Fintype.card I = n ∧
    (∀ z a, V z a → (t z a).card ≤ r) ∧ |contrast p q f g (u ∘ weak V)| = d

theorem upper (h : Attains m k s u n r d) {ε : ℝ} (he : Fits k s Nat.cast u ε)
    (hn : 0 ≤ ε) : d ≤ 2 * ε := by
  obtain ⟨I,X,Y,_,_,_,_,A,p,q,f,g,t,V,hp,hq,hd,ht,hc,hf,hg,_,_,rfl⟩ := h
  exact absolute_bound (u := u) (f := weak V ∘ f) (g := weak V ∘ g) hp hq (within hp hq hf hg) (moments hp hq hd ht hc) he hn

end Mettapedia.Combinatorics.WitnessRigidity.MomentLift
