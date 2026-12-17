import MettapediaFourColor.LocalSheet

/-!
A long staggered band shields each cap from the choice on the other
one. The hypotheses on the band are incidences in the graph and a
single circuit of sockets. No boundary colours are prescribed.
-/
namespace FourColor.Augment.Local.Rails
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {I V : Type} {G : SimpleGraph V} {n : ℕ}
  {C D : Frame G I} {w u : Word I} {P Q : Equiv.Perm I}

inductive Band : Frame G I → Frame G I → Equiv.Perm I → Equiv.Perm I → ℕ → Prop
  | nil (C : Frame G I) (P Q : Equiv.Perm I) : Band C C P Q 0
  | cons {C D E : Frame G I} {P Q : Equiv.Perm I} {n : ℕ}
      (a : Sheet C D P) (b : Band D E Q P n) : Band C E P Q (n+1)

theorem Band.advance (c : Band C D P Q n) (x : V) (b : C.side x) : D.side x := by
  induction c with
  | nil => exact b
  | cons h _ ih => exact ih ((h.grows _).mpr (.inl b))

theorem Band.shore [Nonempty I] (c : Band C D P Q n) (ne : 0 < n)
    (localFlow : ∀ i j, G.Adj i j → ∃ f, Single G i j f) :
    Open C ∧ Open D.flip := by
  cases c with
  | nil => omega
  | cons a b =>
    obtain ⟨_,s⟩ := localFlow _ _ (a.rung (Classical.arbitrary I))
    exact ⟨cap_of_single _ s (C.far _) (C.far _),
      cap_of_single _ s (fun h => h (b.advance _ (a.inside _)))
        (fun h => h (b.advance _ (a.inside _)))⟩

variable [Fintype V] [DecidableRel G.Adj]

theorem Band.carry (c : Band C D P Q n) (g : Geometry G)
    (a : Supplies C w) (z : Weave P Q n w u) : Supplies D u := by
  induction c generalizing w with
  | nil => cases z; exact a
  | cons t _ ih =>
    cases z with
    | cons h weave => exact ih (t.advance g a h) weave

variable [Fintype I]

def Long (I : Type) [Fintype I] (n : ℕ) :=
  4 * (Fintype.card I * (Fintype.card I + 2)) ≤ n

/-- A single coloured cap now supplies *any* balanced word at the other
end. The complete witness is retained. -/
theorem Band.supply (c : Band C D P Q n) (g : Geometry G) (r : Circuit P Q)
    (h : Long I n) (a : Open C) (b : Balanced u) : Supplies D u := by
  obtain ⟨w,d,e⟩ := normalize g a
  exact c.carry g d (r.mix e b h)

theorem Band.colour (c : Band C D P Q n) (g : Geometry G) (r : Circuit P Q)
    (h : Long I n) (a : Open C) (b : Open D.flip) : TaitColorable G := by
  obtain ⟨u,d,e⟩ := normalize g b
  exact seam g (c.supply g r h a e) d

theorem Band.exclusion [Nonempty I] (c : Band C D P Q n) (g : Geometry G)
    (r : Circuit P Q) (h : Long I n)
    (localFlow : ∀ i j, G.Adj i j → ∃ f, Single G i j f) :
    TaitColorable G := by
  have pos := Fintype.card_pos (α := I)
  obtain ⟨a,b⟩ := c.shore (by unfold Long at h; exact lt_of_lt_of_le (by positivity) h) localFlow
  exact c.colour g r h a b

end
end FourColor.Augment.Local.Rails
