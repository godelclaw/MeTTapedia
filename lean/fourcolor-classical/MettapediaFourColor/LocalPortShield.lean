import MettapediaFourColor.LocalPortPulse

/-!
# Where the switched component can go

A chain through the two singleton colours separates the inside
of the interval from the remaining rim. The complementary chain
through the chosen site therefore misses every remote position.
This is a statement about one actual connected component.
-/
namespace FourColor.Augment.Local.Port.Dual
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
open Ten
variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {a : Ink}
  {k : ℕ} [NeZero k] {z : Fin k → W} {s : Ten.Site → Fin k}
  {i j l : Ten.Site} {w v : Word 5} {t : Ten.Phase} {e : Ten.Palette}

namespace PlanarCuts
namespace Pentagon
variable (b : Pentagon H p z s)

omit [NeZero k] in
private theorem ordered_rotate {x y u v : Fin k} (h : Ordered x y u v) : Ordered y u v x :=
  h.elim (fun f => .inr (.inr (.inr f))) (fun e =>
    e.elim Or.inl (fun g => g.elim (fun f => .inr (.inl f)) (fun f => .inr (.inr (.inl f)))))

omit [NeZero k] in
private theorem linear (ord : FiveSites s) {d : Ten.Site} (a : i < j) (c : j < l) (f : l < d) :
    Ordered (s i) (s j) (s l) (s d) := by
  have h (u : Ten.Site) := ord u 0 (.inl rfl)
  rcases (show ∀ x y v w : Ten.Site, x < y → y < v → v < w →
      (x,y,v,w) = (0,1,2,3) ∨ (x,y,v,w) = (0,1,2,4) ∨ (x,y,v,w) = (0,1,3,4) ∨
      (x,y,v,w) = (0,2,3,4) ∨ (x,y,v,w) = (1,2,3,4) by decide +kernel)
      i j l d a c f with e|e|e|e|e <;> simp only [Prod.mk.injEq] at e <;>
      obtain ⟨rfl,rfl,rfl,rfl⟩ := e
  · exact h 3
  · exact ordered_rotate (h 2)
  · exact ordered_rotate (ordered_rotate (h 1))
  · exact ordered_rotate (ordered_rotate (ordered_rotate (h 0)))
  exact h 4

/-- All rim positions on the remaining arc, including its ends. -/
def protectedSite (s : Ten.Site → Fin k) (u : Fin k) :=
  u = s 0 ∨ u = s 4 ∨ ∀ x y v, x < y → y < v → Ordered (s x) (s y) (s v) u

include b

theorem shield (path : Vertex.Route H p q)
    (pulse : Pulse (q ∘ z ∘ s) v i j l a) :
    (Vertex.chains H q a).Reachable (z (s i)) (z (s l)) := by
  obtain ⟨t,link,eq⟩ := b.full.partner path pulse.first pulse.nonzero
  have e : t = l := by
    apply pulse.last
    refine eq.trans ?_
    rw [← pulse.ink]
    simp only [Function.comp_apply,← add_assoc,ink_twice,zero_add]
  rwa [← e]

theorem confined (path : Vertex.Route H p q)
    (pulse : Pulse (q ∘ z ∘ s) v i j l a) {u : Fin k}
    (far : u = s i ∨ u = s l ∨ Ordered (s i) (s j) (s l) u) :
    ¬ (Vertex.chains H q a).Reachable (z (s j)) (z u) := by
  intro link
  have block := b.shield path pulse
  have both : (Vertex.chains H q a).Reachable (z (s j)) (z (s i)) := by
    rcases far with rfl|rfl|h
    · exact link
    · exact link.trans block.symm
    exact (b.disk.ordered_join (Vertex.route_proper b.ok path) pulse.nonzero h block link).symm
  exact (Vertex.two_colours both).elim pulse.apart.1 pulse.apart.2

theorem footprint (path : Vertex.Route H p q)
    (pulse : Pulse (q ∘ z ∘ s) v i j l a) (u : Ten.Site) :
    (Vertex.chains H q a).Reachable (z (s j)) (z (s u)) ↔ i < u ∧ u < l := by
  constructor
  · intro link
    by_contra outside
    refine b.confined path pulse ?_ link
    rcases le_or_gt u i with h|h
    · rcases h.eq_or_lt with rfl|f
      · exact .inl rfl
      exact .inr (.inr (ordered_rotate (linear b.order f pulse.ij pulse.jl)))
    rcases (le_of_not_gt fun e => outside ⟨h,e⟩).eq_or_lt with rfl|f
    · exact .inr (.inl rfl)
    exact .inr (.inr (linear b.order pulse.ij pulse.jl f))
  rintro ⟨lo,hi⟩
  rcases (pulse.run u lo hi).1 with rfl|⟨rfl,eq⟩
  · exact .refl _
  exact Vertex.forced_chain (b.side j) path eq

end Pentagon
end PlanarCuts


end
end FourColor.Augment.Local.Port.Dual
