import MettapediaFourColor.LocalPortDuplexLine

/-!
# The two odd completions agree modulo the gap direction
-/
namespace FourColor.Augment.Local.Port.Vertex.Tally.Duplex
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

variable {W : Type} {G : SimpleGraph W} {x y i j : W} {p q r : W → Ink}
  {a b c d e f t : Ink} {z : Fin 5 → W} {S : Finset (W → Ink)}
  {C : Set W} [Fintype W]
variable [G.LocallyFinite] {R : Data G}

/-- The gap switch produces the other odd field. -/
theorem companion (l : Small G R x z S) (hp : p ∈ S) (m : Readout p z a b c d)
    (u : sign G x p a = 1) : ∃ q ∈ slice G x S z a b c d (p x) 1, q ≠ p ∧ Line p q (a + b) := by
  have v := mem_slice.mpr ⟨hp,rfl,m,u⟩
  have key (e f : Ink) (ne : e ≠ f) (s : hidden G x p e f > 0) :
      ∃ q ∈ slice G x S z a b c d (p x) 1, q ≠ p ∧ Line p q (e + f) := by
    obtain ⟨C,j⟩ := Finset.card_pos.mp s
    exact ⟨_,internal l.toLaw v j ne,changes (Finset.mem_filter.mp j).1 ne,switched _ _ _ _⟩
  have t := gap l hp m
  by_cases k : hidden G x p a b > 0
  · exact key a b m.ab k
  rw [twin m.toNames]
  exact key c d m.cd (by omega)

theorem agree (l : Small G R x z S) (hp : p ∈ S) (m : Readout p z a b c d)
    (u : sign G x p a = 1) (hq : q ∈ S) (same : q ∘ z = p ∘ z) (v : q x = p x)
    (f : sign G x q a = 1) : Line p q (a + b) := by
  obtain ⟨r,g,h⟩ := two (l.half m.toNames (p x) (show 1 < 2 by decide))
    (mem_slice.mpr ⟨hp,rfl,m,u⟩)
  obtain ⟨o,j⟩ := h
  obtain ⟨w,k,ne,s⟩ := companion l hp m u
  by_cases t : q = p
  · rw [t]; exact .refl _ _
  have b : Readout q z a b c d := readout.mpr ⟨m.toNames,same.trans (readout.mp m).2⟩
  rwa [j q (mem_slice.mpr ⟨hq,v,b,f⟩) t,← j w k ne]

theorem intact (l : Small G R x z S) (hp : p ∈ S) (m : Readout p z a b c d)
    (hq : q ∈ S) (same : q ∘ z = p ∘ z) (v : q x = p x)
    (k : Line p q (a + c)) : p = q := by
  obtain ⟨g,f⟩ := clear l hp m
  apply k.fixed m.toNames.acbd (l.closed.good p hp) (l.closed.good q hq) _ v.symm g f
  intro i hi
  obtain ⟨j,rfl⟩ := l.ring.full i hi
  exact (congrFun same j).symm

end
end FourColor.Augment.Local.Port.Vertex.Tally.Duplex
