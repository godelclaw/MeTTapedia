import MettapediaFourColor.LocalPortDuplexEven

/-!
# An occupied sign cannot admit another completion in the same direction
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

omit [Fintype W] in
theorem Line.sites_eq (h : Line p q (a + b)) : sites x p a b = sites x q a b := by
  funext i
  apply propext
  apply and_congr_right
  intro _
  exact (show ∀ x y a b : Ink, x = y ∨ x+(a+b) = y →
    (x = a ∨ x = b ↔ y = a ∨ y = b) by decide +kernel) _ _ _ _ (h i)

variable [G.LocallyFinite] {R : Data G}

theorem Line.parity_eq (k : Line p q (a + b)) (l : Small G R x z S)
    (hp : p ∈ S) (m : Readout p z a b c d)
    (hq : q ∈ S) (v : Readout q z a b c d) :
    sign G x p a = sign G x q a := by
  have u := k.sites_eq (x := x)
  rw [twin m.toNames] at k
  rw [← gap l hp m,← gap l hq v]
  unfold hidden
  rw [u,k.sites_eq]

/-- Two distinct odd fields occupy the entire odd slice. -/
theorem occupy (l : Small G R x z S)
    (hp : p ∈ slice G x S z a b c d t 1) (hq : q ∈ slice G x S z a b c d t 1)
    (ne : p ≠ q) :
    Line p q (a + b) ∧ ∀ r ∈ S, r x = p x → r ∘ z = p ∘ z →
      Line p r (a + b) → r = p ∨ r = q := by
  obtain ⟨p₀,t₀,g₀,e₀⟩ := mem_slice.mp hp
  obtain ⟨p₁,t₁,g₁,e₁⟩ := mem_slice.mp hq
  have h := (readout.mp g₁).2.trans (readout.mp g₀).2.symm
  refine ⟨agree l p₀ g₀ e₀ p₁ h (t₁.trans t₀.symm) e₁,?_⟩
  intro r hr eq rim k
  have g : Readout r z a b c d :=
    readout.mpr ⟨g₀.toNames,rim.trans (readout.mp g₀).2⟩
  have u := k.parity_eq l p₀ g₀ hr g
  have m := mem_slice.mpr ⟨hr,eq.trans t₀,g,u.symm.trans e₀⟩
  obtain ⟨_,_,_,only⟩ := two (l.half g₀.toNames t (show 1 < 2 by decide)) hp
  exact or_iff_not_imp_left.mpr fun h => (only r m h).trans (only q hq ne.symm).symm

end
end FourColor.Augment.Local.Port.Vertex.Tally.Duplex
