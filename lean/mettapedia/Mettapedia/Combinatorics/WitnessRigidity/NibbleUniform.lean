import Mettapedia.Combinatorics.WitnessRigidity.NibbleParity

/-!
# Counting by translations of the parity subspace
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Nibble
open Finset PromiseDepth Concentration Real
open scoped Classical

noncomputable section

variable {V E X Y : Type} {H : E → Finset V} {v u : V} {e f : E}
variable {S L U : Finset V} {A B R : Finset E} {k t j n l : ℕ}
variable {D δ ρ h a b x y ε p z η : ℝ} {μ : X → ℝ} {F : X → Finset V}


variable {G : Finset (Finset V)} {r : ℕ}


def fair (X : Type) [Fintype X] (_ : X) := (Fintype.card X : ℝ)⁻¹

theorem fair_law (X : Type) [Fintype X] [Nonempty X] : CrossMass.Distribution (fair X) := by
  refine ⟨fun _ => by unfold fair; positivity,?_⟩
  have hp : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [fair,hp]

theorem fair_perm [Fintype X] (σ : Equiv.Perm X) (f : X → ℝ) :
    mean (fair X) (fun x => f (σ x)) = mean (fair X) f :=
  Fintype.sum_equiv σ _ _ (by intros; rfl)

theorem fair_half [Fintype X] (σ : Equiv.Perm X) (f g : X → ℝ)
    (h : ∀ x, f x + f (σ x) = g x) :
    mean (fair X) f = mean (fair X) g / 2 := by
  have hh : mean (fair X) g = mean (fair X) (fun x => f x + f (σ x)) := by
    exact congrArg (mean (fair X)) (funext h).symm
  rw [mean_add,fair_perm] at hh
  linarith

theorem hit_complement (x : Bit) (P : Prop) :
    hit (x = 0 ∧ P) + hit (x+1 = 0 ∧ P) = hit P := by
  have hh := (by decide : ∀ a : Bit, a = 0 ∨ a = 1) x
  have he := (by decide : (1:Bit)+1 = 0)
  rcases hh with rfl|rfl <;> simp [he,hit]

variable [Fintype V]

theorem Apart.half (hg : Apart G) (hr : ∀ T ∈ G, T.card = r)
    (hs : S.card + 1 < 2*r) (hv : v ∉ S) :
    survive (fair (Color G)) silent (insert v S) =
      survive (fair (Color G)) silent S / 2 := by
  obtain ⟨z,hz,he⟩ := hg.flip hr hs hv
  apply fair_half (Equiv.addRight z)
  intro x
  change hit (insert v S ⊆ silent x) + hit (insert v S ⊆ silent (x+z)) = _
  have hh : S ⊆ silent (x+z) ↔ S ⊆ silent x := by
    rw [silent_iff,silent_iff]
    exact forall_congr' fun i => forall_congr' fun hi => by rw [label_add,he i hi,add_zero]
  rw [insert_subset_iff,insert_subset_iff,silent_mem,silent_mem,label_add,hz,hh]
  exact hit_complement _ _

theorem Apart.marginal (hg : Apart G) (hr : ∀ T ∈ G, T.card = r) (hs : S.card < 2*r) :
    survive (fair (Color G)) silent S = (1/2)^S.card := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [survive,empty_subset,hit_true,mean_const (fair_law _),card_empty,pow_zero]
  | @insert v S hv ih =>
    rw [card_insert_of_notMem hv] at hs
    rw [hg.half hr hs hv,ih (by omega),card_insert_of_notMem hv,pow_succ]
    ring

end

end Mettapedia.Combinatorics.WitnessRigidity.Nibble
