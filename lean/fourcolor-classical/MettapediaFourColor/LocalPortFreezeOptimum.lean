import MettapediaFourColor.LocalPortFreezeCompleted

/-!
# The exact peak for every nonempty marking
-/
namespace FourColor.Augment.Local.Port.Vertex.Freeze
open SimpleGraph Relation Equiv Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Circle
variable {I : Type} [Fintype I] [DecidableEq I] {c : Circle I} {h : ℕ}
open Node
local notation "V" => Node c h

/-- Either a move can traverse all levels, or every sector is marked
and a whole first ring can turn. -/
def Fits (c : Circle I) (h n : ℕ) :=
  h + 1 ≤ n ∨ (∀ i, i ∈ c.marked) ∧ Fintype.card I * 2 ≤ n

theorem lower_limit (active : c.marked.Nonempty) {n : ℕ} {p : Node c h → Ink}
    (ok : Proper (c.mesh h) p)
    (steps : ReflTransGen (Budget (c.opened h) n) (c.initial.paint h) p) : c.Fits h n := by
  by_cases a : h + 1 ≤ n
  · exact .inl a
  by_cases w : n < Fintype.card I * 2
  · obtain ⟨s,v,d⟩ := must_touch active ok
    have e := history (guarded (c.keep h s)) (by simpa using w)
      (by rw [Fintype.card_fin]; omega) (fun _ _ => rfl) steps
    exact (d (e 0 v)).elim
  refine .inr ⟨?_,Nat.le_of_not_gt w⟩
  intro i
  by_contra x
  exact a (below p active (.inr ⟨i,x⟩) ok steps)

theorem upper_limit {n : ℕ} (a : c.Fits h n) :
    ∃ p, Proper (c.mesh h) p ∧
      ReflTransGen (Pick (c.opened h) n) (c.initial.paint h) p := by
  rcases a with le|⟨all,e⟩
  · exact ⟨_,paint_all _ _ (fun _ => true),run _ n (fun _ _ => le)⟩
  exact ring_cost all n e

theorem optimum (active : c.marked.Nonempty) (h n : ℕ) :
    ((∃ p, Proper (c.mesh h) p ∧
        ReflTransGen (Budget (c.opened h) n) (c.initial.paint h) p) ↔ c.Fits h n) ∧
    ((∃ p, Proper (c.mesh h) p ∧
        ReflTransGen (Pick (c.opened h) n) (c.initial.paint h) p) ↔ c.Fits h n) := by
  refine ⟨⟨?_,?_⟩,⟨?_,upper_limit⟩⟩
  · rintro ⟨p,ok,steps⟩
    exact lower_limit active ok steps
  · intro l
    obtain ⟨p,d,r⟩ := upper_limit l
    exact ⟨p,d,ReflTransGen.mono (fun _ _ e => e.2) _ _ r⟩
  rintro ⟨p,d,r⟩
  exact lower_limit active d (ReflTransGen.mono (fun _ _ e => e.2) _ _ r)

/-- On the same two eight-column caps, inserting the last pair can
make the optimal peak arbitrarily smaller. -/
theorem contrast (h n : ℕ) :
    let a := exampleCycle 0 {0,1,2}
    let b := exampleCycle 0 Finset.univ
    ((∃ p, Proper (a.mesh h) p ∧
      ReflTransGen (Budget (a.opened h) n) (a.initial.paint h) p) ↔ h + 1 ≤ n) ∧
    ((∃ p, Proper (b.mesh h) p ∧
      ReflTransGen (Pick (b.opened h) n) (b.initial.paint h) p) ↔ min (h + 1) 8 ≤ n) := by
  intro a b
  have act : a.marked.Nonempty := ⟨0,by decide +kernel⟩
  have act' : b.marked.Nonempty := ⟨0,by decide +kernel⟩
  have full : ∀ i, i ∈ b.marked := fun _ => Finset.mem_univ _
  refine ⟨(threshold act (.inr ⟨3,by decide +kernel⟩) _).1,?_⟩
  rw [(optimum act' h n).2,Fits,min_le_iff]
  simp only [full,implies_true,true_and,Fintype.card_fin]

end Circle

end
end FourColor.Augment.Local.Port.Vertex.Freeze
