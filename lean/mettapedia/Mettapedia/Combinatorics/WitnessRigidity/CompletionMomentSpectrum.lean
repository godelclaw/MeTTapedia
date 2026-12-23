import Mettapedia.Combinatorics.WitnessRigidity.CompletionMomentWeakness

/-!
# The number of possible positive weakness values bounds the size of a necessary cover
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.CompletionMoment
open Finset Mettapedia.Combinatorics.WitnessRigidity.JointTest
  Mettapedia.Combinatorics.WitnessRigidity.ObservationLaw
open scoped Classical
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {X Y W : Type*} [Fintype X] [Fintype Y] [Fintype W] {A : I → Type*}
variable {p : X → ℝ} {q : Y → ℝ} {f : X → ∀ i, A i} {g : Y → ∀ i, A i}
variable {t : (∀ i, A i) → W → Finset I} {w : (∀ i, A i) → W → ℝ}
variable {k r : ℕ}
variable {V : (∀ i, A i) → W → Prop}

theorem interpolate (s : Finset ℝ) (u : ℝ → ℝ) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ s.card ∧
        ∀ x, x = 0 ∨ x ∈ s → P.eval x = u x := by
  let T := insert 0 s
  have he : Set.InjOn (id : ℝ → ℝ) T := Set.injOn_id _
  refine ⟨Lagrange.interpolate T id u,?_,fun x hx =>
    Lagrange.eval_interpolate_at_node u he (mem_insert.mpr hx)⟩
  apply Polynomial.natDegree_le_iff_degree_le.mpr
  have ht : T.card - 1 ≤ s.card := by have := card_insert_le 0 s; unfold T; omega
  exact (Lagrange.degree_interpolate_le u he).trans (WithBot.coe_le_coe.mpr ht)

theorem spectrum (hp : Law p) (hq : Law q) (h : Deletions p q f g) (ht : Local t w)
    (s : Finset ℝ) (hs : ∀ z, mass p f z ≠ mass q g z → amount w z ≠ 0 → amount w z ∈ s)
    (u : ℝ → ℝ) (hd : contrast p q f g (u ∘ amount w) ≠ 0) :
    Exposes p q f g t w s.card := by
  obtain ⟨P,hP,he⟩ := interpolate s u
  have hh : contrast p q f g (fun z => P.eval (amount w z)) ≠ 0 := by
    refine ne_of_eq_of_ne (test_congr ?_) hd
    exact fun z hz => he _ (or_iff_not_imp_left.mpr (hs z hz))
  exact (polynomial hp hq h ht P hh).mono hP

def accepted {Z : Type*} (V : Z → W → Prop) := JointTest.bit (fun z => ∃ a, V z a)

theorem weakness (hp : Law p) (hq : Law q) (h : Deletions p q f g)
    (ht : Local t (unit V)) (s : Finset ℕ)
    (hs : ∀ z, mass p f z ≠ mass q g z → 0 < weak V z → weak V z ∈ s)
    (hd : contrast p q f g (accepted V) ≠ 0) :
    Exposes p q f g t (unit V) s.card := by
  let u := fun a : ℝ => if 0 < a then (1 : ℝ) else 0
  have he : u ∘ amount (unit V) = accepted V := by
    funext z
    simp [u,accepted,JointTest.bit,count,accepts]
  rw [← he] at hd
  refine (spectrum hp hq h ht (s.image (Nat.cast : ℕ → ℝ)) ?_ u hd).mono card_image_le
  intro z hz hn
  rw [count] at hn ⊢
  exact mem_image_of_mem _ (hs z hz (Nat.pos_of_ne_zero (by exact_mod_cast hn)))

theorem width (hp : Law p) (hq : Law q) (h : Deletions p q f g)
    (ht : Local t (unit V)) (s : Finset ℕ)
    (hs : ∀ z, mass p f z ≠ mass q g z → 0 < weak V z → weak V z ∈ s)
    (hr : ∀ z a, V z a → (t z a).card ≤ r)
    (hd : contrast p q f g (accepted V) ≠ 0) :
    Fintype.card I ≤ s.card * r :=
  cost (weakness hp hq h ht s hs hd) (fun z a ha => hr z a ((active _ _ _).mp ha))

end Mettapedia.Combinatorics.WitnessRigidity.CompletionMoment
