import MettapediaFourColor.LocalPortStripe

/-!
# One exchange for a wheel with a paired petal

In the alternating case, test connectivity of the two free positions
on either side of one retained hat. If disconnected, moving just one
component changes the list at some but not all petals. If connected,
the complementary component at this hat misses every other hat by
planar separation. The striped reconstruction then applies.
-/
namespace FourColor.Augment.Local.Port.Wheel
open SimpleGraph Mettapedia.GraphTheory.FourColor PhysicalKempeBoundary
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {n : ℕ}
  {sites : Fin (n + 2) → Set W} {hats : Set W} {free : Fin (n + 2) → W}
  {i : Fin (n + 2)} {r : W} {a b t : Ink}

def One (H : SimpleGraph W) (p q : W → Ink) := q = p ∨ Vertex.Step H p q

theorem One.proper (ok : Vertex.Proper H p) (e : One H p q) : Vertex.Proper H q := by
  rcases e with rfl|⟨t,_,r,rfl⟩
  · exact ok
  exact Vertex.flip_proper ok

/-- An implication about two *actual* sets of paths in a single exterior. -/
def Crossing (H : SimpleGraph W) (p : W → Ink) (hats : Set W)
    (r v w : W) : Prop :=
  ∀ t, bit t (p r) ≠ bit t (p v) → p v = p w →
    (Vertex.chains H p t).Reachable v w →
    ∀ s ∈ hats, p s = p r → (Vertex.chains H p t).Reachable r s → s = r

theorem off {a' : W} (e : bit t (p r) ≠ bit t (p a')) : Vertex.flip H p t r a' = p a' := by
  have no : ¬ (Vertex.chains H p t).Reachable r a' := by
    intro reach
    apply e
    rcases Vertex.two_colours reach with h|h
    · rw [h]
    rw [h]
    exact (show ∀ x t : Ink, bit t x = bit t (x+t) by decide +kernel) _ _
  exact ite_eq_right no

theorem change (v : W) : Vertex.flip H p t v v = p v + t :=
  ite_eq_left (SimpleGraph.Reachable.refl _)

theorem repair (port : ∀ j v, v ∈ sites j → v ∈ hats ∨ v = free j)
    (fixed : ∀ v ∈ hats, p v = b) (other : ∀ j, p (free j) ≠ b)
    (here : r ∈ hats)
    (sole : ∀ v ∈ sites i, v ∈ hats → v = r)
    (touch : ∀ j, r ∈ sites j → j = i - 1 ∨ j = i)
    (separate : Crossing H p hats r (free i) (free (i - 1))) :
    ∃ q, One H p q ∧ ∃ c x, Fill sites q c x := by
  by_cases same : ∀ j, p (free j) = p (free 0)
  swap
  · exact ⟨p,.inl rfl,b,varied fixed other port same⟩
  let a := p (free 0)
  have diff : a ≠ b := other 0
  obtain ⟨t,nz,sep,side⟩ := (show ∀ a b : Ink, a ≠ b →
    ∃ t : Ink, t ≠ 0 ∧ a + b ≠ t ∧ bit t b ≠ bit t a by decide +kernel) _ _ diff
  have apart (v) (h : v ∈ hats) (j) : bit t (p v) ≠ bit t (p (free j)) := by
    rw [fixed v h,same j]
    exact side
  by_cases joined : (Vertex.chains H p t).Reachable (free i) (free (i - 1))
  · let q := Vertex.flip H p t r
    have stays (j) : q (free j) = a := (off (apart r here j)).trans (same j)
    have moved : q r = b + t := (change _).trans (congrArg (· + t) (fixed _ here))
    have unchanged (v) (hv : v ∈ hats) (ne : v ≠ r) : q v = b := by
      have no : ¬(Vertex.chains H p t).Reachable r v := fun h =>
        ne (separate t (apart r here i) ((same i).trans (same _).symm) joined v hv
          ((fixed _ hv).trans (fixed _ here).symm) h)
      exact (ite_eq_right no).trans (fixed v hv)
    refine ⟨q,.inr ⟨t,nz,r,rfl⟩,a,released (i := i) diff nz sep ?_ ?_⟩
    · intro v h
      rcases port _ _ h with r|rfl
      · exact .inr ((congrArg q (sole _ h r)).trans moved)
      exact .inl (stays _)
    intro j v h
    rcases port _ _ h with k|rfl
    · by_cases eq : v = r
      · subst v
        exact .inr (.inr ⟨moved,touch _ h⟩)
      exact .inr (.inl (unchanged v k eq))
    exact .inl (stays _)
  let q := Vertex.flip H p t (free i)
  have hats_same (v) (h : v ∈ hats) : q v = b :=
    (off (apart v h i).symm).trans (fixed _ h)
  have free_ne (j) : q (free j) ≠ b := by
    unfold q Vertex.flip
    split
    · rw [same j]
      exact (show ∀ a b t : Ink, a + b ≠ t → a + t ≠ b by decide +kernel) _ _ _ sep
    exact other _
  refine ⟨q,.inr ⟨t,nz,free i,rfl⟩,b,varied hats_same free_ne port ?_⟩
  intro flat
  have e := (flat i).trans (flat (i-1)).symm
  have u : q (free i) = a + t := (change _).trans (congrArg (· + t) (same i))
  have v : q (free (i-1)) = a := (ite_eq_right joined).trans (same _)
  rw [u,v] at e
  exact nz (add_left_cancel (e.trans (add_zero _).symm))

end
end FourColor.Augment.Local.Port.Wheel
