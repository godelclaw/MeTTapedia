import Mettapedia.Combinatorics.WitnessRigidity.MassIntrinsic

/-!
# A chain of ideals allowing every plane and all square-zero quotients
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Mass
open Finset Module Peirce
open scoped Classical
open Jet

variable {V : Type*} [AddCommGroup V] [Module F V] [Fintype V]
  {K T : Submodule F V} {B : V →ₗ[F] V →ₗ[F] V}

def Step (B : V →ₗ[F] V →ₗ[F] V) (K T : Submodule F V) : Prop :=
  finrank F K = finrank F T + 1 ∨ finrank F K = finrank F T + 2 ∨ ∀ e ∈ K, B e e ∈ T

theorem advance (v : Traced B K (finrank F V - finrank F K)) (a : T ≤ K)
    (s : Plane.Stable K B) (h : ∀ x y, B x y = B y x) (t : Step B K T) :
    Traced B T (finrank F V - finrank F T) := by
  have u := Submodule.finrank_le K
  have l := Submodule.finrank_mono a
  by_cases q : ∀ e ∈ K, B e e ∈ T
  · have r : finrank F K = finrank F T + (finrank F K - finrank F T) := by omega
    rw [show finrank F V - finrank F T =
        finrank F V - finrank F K + (finrank F K - finrank F T) by omega]
    exact v.zero a s h r q
  rcases t with r|r|r
  · push Not at q
    obtain ⟨e,j,p⟩ := q
    rw [show finrank F V - finrank F T = finrank F V - finrank F K + 1 by omega]
    exact v.one a s h e j p
  · rw [show finrank F V - finrank F T = finrank F V - finrank F K + 2 by omega]
    exact v.plane a s h r
  exact (q r).elim

inductive Chain (B : V →ₗ[F] V →ₗ[F] V) : Submodule F V → Prop where
  | start : Chain B ⊤
  | step {K T : Submodule F V} : Chain B K → T ≤ K → Plane.Stable T B → Step B K T → Chain B T

omit [Fintype V] in
theorem Chain.stable (p : Chain B K) : Plane.Stable K B := by
  cases p with
  | start => exact fun _ _ _ => Submodule.mem_top
  | step _ _ a _ => exact a

theorem Chain.traced (p : Chain B K) (h : ∀ x y, B x y = B y x) :
    Traced B K (finrank F V - finrank F K) := by
  induction p with
  | start =>
    rw [finrank_top, tsub_self]
    exact ⟨0,Mass.start _⟩
  | step p a _ b ih => exact advance ih a p.stable h b

theorem Traced.count (t : Traced B ⊥ (finrank F V)) :
    2 ^ finrank F V ≤ #(univ.image (value B)) := by
  obtain ⟨E,v⟩ := t
  refine v.count.trans (le_trans (card_le_card ?_) (card_image_le (f := (⊥ : Submodule F V).mkQ)))
  intro z a
  obtain ⟨x,_,rfl⟩ := mem_image.mp a
  exact mem_image_of_mem _ (mem_image_of_mem _ (mem_univ (E x)))

theorem Chain.sharp (p : Chain B ⊥) (h : ∀ x y, B x y = B y x) :
    2 ^ finrank F V ≤ #(univ.image (value B)) := by
  have t := p.traced h
  rw [finrank_bot,tsub_zero] at t
  exact t.count

open Cross.Ternary (Word jacobian eval)
variable {I Y : Type*} [AddCommGroup Y] [Module F Y] [DecidableEq Y]
    {E : V →ₗ[F] Word I} {R : Y →ₗ[F] V} {c : Word I} {d : Y}
    {L : Word I →ₗ[F] Y} {Q : Word I →ₗ[F] Word I →ₗ[F] Y}

theorem flat (G : Finset (Word I)) (g : ∀ x, c + E x ∈ G)
    (j : ∀ x, R (jacobian L Q c (E x)) = x)
    (p : Chain (normalized Q E R) ⊥) :
    2 ^ finrank F V ≤ #(G.image (eval d L Q)) := by
  have t := projected (d := d) G g j
  rw [show points (⊤ : Submodule F V) = univ by ext; simp] at t
  exact (p.sharp (fun x y => by
    change -(R (Q (E x) (E y) + Q (E y) (E x))) =
      -(R (Q (E y) (E x) + Q (E x) (E y)))
    rw [add_comm])).trans t

end Mettapedia.Combinatorics.WitnessRigidity.Mass
