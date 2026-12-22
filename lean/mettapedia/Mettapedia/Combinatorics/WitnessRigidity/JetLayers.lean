import Mettapedia.Combinatorics.WitnessRigidity.JetStep

/-!
# Ideal chains with square-zero quotients of unrestricted dimension
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Jet
open Finset Module Peirce
open scoped Classical

variable {V : Type*} [AddCommGroup V] [Module F V] [Fintype V]
  {K T : Submodule F V} {B : V →ₗ[F] V →ₗ[F] V}

/-- Each step is either one dimensional or has zero internal squares.
The action of the other directions on the quotient may mix it freely. -/
inductive Layers (B : V →ₗ[F] V →ₗ[F] V) : Submodule F V → Prop where
  | start : Layers B ⊤
  | step {K T : Submodule F V} : Layers B K → T ≤ K → Plane.Stable T B →
      (finrank F K = finrank F T + 1 ∨ ∀ e ∈ K, B e e ∈ T) → Layers B T

omit [Fintype V] in
theorem Layers.stable (p : Layers B K) : Plane.Stable K B := by
  cases p with
  | start => exact fun _ _ _ => Submodule.mem_top
  | step _ _ a _ => exact a

theorem Layers.seen (p : Layers B K) (h : ∀ x y, B x y = B y x) :
    Seen B K (finrank F V - finrank F K) := by
  induction p with
  | start =>
    rw [finrank_top, tsub_self]
    exact ⟨0,origin _⟩
  | @step K T p a _ b ih =>
    have u := Submodule.finrank_le K
    have l := Submodule.finrank_mono a
    by_cases q : ∀ e ∈ K, B e e ∈ T
    · have r : finrank F K = finrank F T + (finrank F K - finrank F T) := by omega
      rw [show finrank F V - finrank F T =
          finrank F V - finrank F K + (finrank F K - finrank F T) by omega]
      exact ih.zero a p.stable h r q
    have r := b.resolve_right q
    push Not at q
    obtain ⟨e,j,v⟩ := q
    rw [show finrank F V - finrank F T = finrank F V - finrank F K + 1 by omega]
    exact ih.one a p.stable h e j v

theorem Layers.sharp (p : Layers B ⊥) (h : ∀ x y, B x y = B y x) :
    2 ^ finrank F V ≤ #(univ.image (value B)) := by
  have t := p.seen h
  rw [finrank_bot,tsub_zero] at t
  obtain ⟨E,v⟩ := t
  refine v.count.trans (le_trans (card_le_card ?_) (card_image_le (f := (⊥ : Submodule F V).mkQ)))
  intro z a
  obtain ⟨x,_,rfl⟩ := mem_image.mp a
  exact mem_image_of_mem _ (mem_image_of_mem _ (mem_univ (E x)))

open Cross.Ternary (Word jacobian eval)
variable {I Y : Type*} [AddCommGroup Y] [Module F Y] [DecidableEq Y]
    {E : V →ₗ[F] Word I} {R : Y →ₗ[F] V} {c : Word I} {d : Y}
    {L : Word I →ₗ[F] Y} {Q : Word I →ₗ[F] Word I →ₗ[F] Y}

theorem flat (G : Finset (Word I)) (g : ∀ x, c + E x ∈ G)
    (j : ∀ x, R (jacobian L Q c (E x)) = x)
    (p : Layers (normalized Q E R) ⊥) :
    2 ^ finrank F V ≤ #(G.image (eval d L Q)) := by
  have t := projected (d := d) G g j
  rw [show points (⊤ : Submodule F V) = univ by ext; simp] at t
  exact (p.sharp (fun x y => by
    change -(R (Q (E x) (E y) + Q (E y) (E x))) =
      -(R (Q (E y) (E x) + Q (E x) (E y)))
    rw [add_comm])).trans t

end Mettapedia.Combinatorics.WitnessRigidity.Jet
