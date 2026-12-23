import Mettapedia.Combinatorics.WitnessRigidity.PublicDepthBinary

/-!
# A binary realization for arbitrary collections of columns
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.PublicDepth
open Set Interleaving Interleaving.Tree Interleaving.Three
open scoped Classical
variable {m n d : ℕ} {f g : Game}
variable {k r : ℕ}
variable {I J : Type*} {R : I → J → Prop}
theorem binary_upper (hn : n+1 ≤ 2^k) (R : Fin n → J → Prop) :
    Binary (17+3*k) R := by
  obtain ⟨m,d,_,hm,a,ha⟩ := pool k
  let row : Fin (n+1) → Letter m := fun i => (Fin.castLE (hn.trans hm) i,false)
  have he : Function.Injective row := by
    intro i j h
    exact Fin.ext (congrArg (fun u : Letter m => u.1.val) h)
  let marked (j : J) := {u : Fin (n+1) // u = 0 ∨ ∃ i, i.succ = u ∧ R i j}
  let someMark (j : J) : Nonempty (marked j) := ⟨⟨0,.inl rfl⟩⟩
  let g (i : Fin n) := (a.play (row i.succ)).dual
  let b (j : J) : Game := choose (someMark j) fun u => a.play (row u.val)
  refine realize_binary g b (fun i => (ha _).swap.raise (by omega)) ?_ ?_ ?_ ?_
  · intro j
    rw [show 17+3*k = 17+2*k+k by omega]
    let _ : Fintype (marked j) := inferInstanceAs
      (Fintype {u : Fin (n+1) // u = 0 ∨ ∃ i : Fin n, i.succ = u ∧ R i j})
    apply balance _ (fun _ => ha _)
    have hh := Fintype.card_le_of_injective (fun t : marked j => t.val) Subtype.val_injective
    simpa using hh.trans (show Fintype.card (Fin (n+1)) ≤ 2^k by simpa using hn)
  · intro i p
    unfold g
    rw [dual_force,a.localTest,majority_dual]
  · intro j p
    constructor
    · rintro ⟨u,hu⟩
      exact (a.localTest (row u.val) p).mp hu
    intro h
    obtain ⟨u⟩ := someMark j
    exact ⟨u,(a.localTest _ p).mpr h⟩
  intro i j
  change a.play (row i.succ) ≤ b j ↔ _
  constructor
  · intro h
    obtain ⟨u,hu⟩ := a.avoid (h := someMark j) (fun u => row u.val) (row i.succ) h
    have hh := u.property
    rw [he hu] at hh
    simpa using hh
  intro hr
  exact choose_le.mp (le_refl (b j)) ⟨i.succ,.inr ⟨i,rfl,hr⟩⟩

end Mettapedia.Combinatorics.WitnessRigidity.PublicDepth
