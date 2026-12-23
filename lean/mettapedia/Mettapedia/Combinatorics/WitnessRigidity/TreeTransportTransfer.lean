import Mettapedia.Combinatorics.WitnessRigidity.TreeTransportBest

/-!
# When every optimal plan remains optimal after a change of price

Agreement of strict preferences suffices for a shared optimum.
Preserving all optima also requires preserving the relevant ties.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.TreeTransport
open Finset JointTest
open scoped Classical


variable {X Y : Type*} {d e : X → Y → ℝ} {π : X × Y → ℝ}

def Refines (d e : X → Y → ℝ) : Prop :=
  ∀ x y u v, Prefers e x y u v → Prefers d x y u v

theorem Stable.transfer (hs : Stable π d) (h : Refines d e) : Stable π e :=
  fun x y u v hx hu hf => hs x y u v hx hu (h x v u y hf)

theorem stable_pair {x u : X} {y v : Y} :
    Stable (pair (x,y) (u,v)) d ↔ ¬ Prefers d x v u y := by
  constructor
  · intro hs
    exact hs x y u v (pair_pos.mpr (.inl rfl)) (pair_pos.mpr (.inr rfl))
  intro h i j k l hij hkl
  simp only [pair_pos,Prod.mk.injEq] at hij hkl
  rcases hij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases hkl with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    unfold Prefers at * <;> linarith

theorem pair_joint [Fintype X] [Fintype Y] (x u : X) (y v : Y) :
    Joint (pair x u) (pair y v) (pair (x,y) (u,v)) := by
  refine ⟨(pair_law _ _).nn,?_,?_⟩
  · intro i
    simp [pair,atom,sum_add_distrib,ite_and]
  intro j
  simp [pair,atom,sum_add_distrib,ite_and]

variable [Fintype X]

def Transfers (d e : X → X → ℝ) : Prop :=
  ∀ p q π, Law p → Law q → Joint p q π → Best p q π d → Best p q π e

theorem transfer_iff {D E : X → X → ℝ} (hd : Four D) (he : Four E) :
    Transfers D E ↔ Refines D E := by
  constructor
  · intro h x y u v hf
    by_contra hn
    have hj := pair_joint x u v y
    have hb := (stable_pair.mpr hn).best hj hd
    exact stable_pair.mp ((h _ _ _ (pair_law _ _) (pair_law _ _) hj hb).stable hj) hf
  intro h p q μ _ _ hj hb
  exact ((hb.stable hj).transfer h).best hj he

omit [Fintype X] in
theorem refines_add (h : Aligned d e) : Refines (d + e) d := by
  intro x y u v hp
  have he := le_of_not_gt (h x y u v hp)
  unfold Prefers at *
  simp only [Pi.add_apply]
  linarith


end Mettapedia.Combinatorics.WitnessRigidity.TreeTransport
