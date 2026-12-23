import Mettapedia.Combinatorics.WitnessRigidity.PublicDepthTower

/-!
# Any prescribed table with one extra move
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.PublicDepth
open Set Interleaving Interleaving.Tree Interleaving.Three
open scoped Classical
variable {m n d : ℕ} {f g : Game}
def realizes {Y : Type*} (d : ℕ) (R : Fin n → Y → Prop) :=
  ∃ (g : Fin n → Game) (h : Y → Game),
    (∀ i, Within d (g i)) ∧ (∀ j, Within d (h j)) ∧
    (∀ i p, (g i).guarantees p ↔ majority p) ∧ (∀ j p, (h j).guarantees p ↔ majority p) ∧
    (∀ i j, Joint Eq (g i) (h j) ↔ R i j)

theorem Family.realize (a : Family m d) (hm : 0 < m) (h : n ≤ m)
    {Y : Type*} (R : Fin n → Y → Prop) : realizes (d+1) R := by
  let row : Fin n → Letter m := fun i => (Fin.castLE h i,true)
  let opts (j : Y) := {u : Letter m // u.2 = false ∨ ∃ i, row i = u ∧ R i j}
  let someOpt (j : Y) : Nonempty (opts j) := ⟨⟨(⟨0,hm⟩,false),.inl rfl⟩⟩
  let g (i : Fin n) := (a.play (row i)).dual
  let b (j : Y) : Game := choose (someOpt j) fun u => a.play u.val
  refine ⟨g,b,fun i => later (reverse (a.bound _)) (Nat.le_succ d),?_,?_,?_,?_⟩
  · intro j
    exact ⟨inferInstanceAs (Finite {u : Letter m // u.2 = false ∨ ∃ i, row i = u ∧ R i j}),
      fun _ => a.bound _⟩
  · intro i p
    rw [show g i = _ from rfl,dual_force,a.localTest,majority_dual]
  · intro j p
    constructor
    · rintro ⟨u,hu⟩
      exact (a.localTest u.val p).mp hu
    intro hp
    obtain ⟨u⟩ := someOpt j
    exact ⟨u,(a.localTest _ p).mpr hp⟩
  intro i j
  change a.play (row i) ≤ b j ↔ _
  constructor
  · intro he
    obtain ⟨u,hu⟩ := a.avoid (h := someOpt j) (fun u => u.val) (row i) he
    have hh := u.property
    rw [hu] at hh
    rcases hh with hh|⟨t,ht,hr⟩
    · contradiction
    have he : t = i := Fin.ext (congrArg (fun w : Letter m => w.1.val) ht)
    exact he ▸ hr
  intro hr
  exact choose_le.mp (le_refl (b j)) ⟨row i,.inr ⟨i,rfl,hr⟩⟩

theorem upper (h : n ≤ tower d) {Y : Type*} (R : Fin n → Y → Prop) :
    realizes (14+d) R := by
  obtain ⟨m,hm,⟨a⟩⟩ := families d
  rw [show 14+d = 13+d+1 by omega]
  exact a.realize (by omega) (by omega) R

end Mettapedia.Combinatorics.WitnessRigidity.PublicDepth
