import Mettapedia.Combinatorics.WitnessRigidity.ThreePointSign

/-!
# An unsorted local minimum cannot have both signs
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ThreePoint
open Finset JointTest LinearBudget
open scoped Classical

variable {X I : Type*} [Lattice X]
variable {f : X → ℝ} {x y z : X}

noncomputable section

/-- Every incomparable pair in the support strictly increases
the cost if it is replaced by its meet and join. -/
def Stuck (S : X → Prop) (f : X → ℝ) :=
  ∀ x, S x → ∀ y, S y → (x ≤ y ∨ y ≤ x) ∨ Rises f x y

variable {S : X → Prop}

theorem Stuck.no_positive (hs : Stuck S f) (h : Test f)
    (hx : S x) (hy : S y) (hz : S z) (hp : 0 < f x) (hn : f z < 0)
    (hr : Rises f x y) : False := by
  have hc := (hs x hx z hz).resolve_right (opposed h hp hn)
  have ha := (h.sign hr).resolve_right fun hb => hp.not_ge (hb.2 _ (first x y))
  rcases hs z hz y hy with he|he
  · exact hn.not_ge (ha.2 _ (aligned hc he.symm))
  have hb := (h.sign he).resolve_left fun ha => hn.not_ge (ha.2 _ (first z y))
  exact collision hr ha hb hc.symm

theorem Stuck.no_negative (hs : Stuck S f) (h : Test f)
    (hx : S x) (hy : S y) (hz : S z) (hn : f x < 0) (hp : 0 < f z)
    (hr : Rises f x y) : False := by
  have hc := (hs z hz x hx).resolve_right (opposed h hp hn)
  have hb := (h.sign hr).resolve_left fun ha => hn.not_ge (ha.2 _ (first x y))
  rcases hs z hz y hy with he|he
  · exact hp.not_ge (hb.2 _ (aligned hc.symm he.symm))
  have ha := (h.sign he).resolve_right fun hb => hp.not_ge (hb.2 _ (first z y))
  exact collision he ha hb hc.symm

theorem Stuck.mixed (hs : Stuck S f) (h : Test f) (hp : ∃ a, S a ∧ 0 < f a)
    (hn : ∃ b, S b ∧ f b < 0) (x : X) (hx : S x) (y : X) (hy : S y) :
    x ≤ y ∨ y ≤ x := by
  obtain ⟨a,ha,ha'⟩ := hp
  obtain ⟨b,hb,hb'⟩ := hn
  refine (hs x hx y hy).resolve_right fun hr => ?_
  have h₀ : f x = 0 := le_antisymm
    (le_of_not_gt fun h' => hs.no_positive h hx hy hb h' hb' hr)
    (le_of_not_gt fun h' => hs.no_negative h hx hy ha h' ha' hr)
  have h₁ : f y = 0 := le_antisymm
    (le_of_not_gt fun h' => hs.no_positive h hy hx hb h' hb' hr.symm)
    (le_of_not_gt fun h' => hs.no_negative h hy hx ha h' ha' hr.symm)
  rcases h.sign hr with ⟨he,_⟩|⟨he,_⟩ <;> linarith

end

end Mettapedia.Combinatorics.WitnessRigidity.ThreePoint
