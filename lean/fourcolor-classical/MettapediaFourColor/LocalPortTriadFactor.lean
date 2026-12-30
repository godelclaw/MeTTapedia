import MettapediaFourColor.LocalPortTriadProject

/-!
# The test separates into five rim sums and the remaining triangles
-/
namespace FourColor.Augment.Local.Port.Vertex.Tally.Triad
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open Port.Dual Binary.Restore
variable {W : Type} {G : SimpleGraph W} {x u v w : W} {p : W → Ink} {z : Fin 5 → W}
  {k : Fin 5}
  {I : Type} [Fintype I] {P : I → W → Ink} {c : I → Trit} {K : I → Fin 5}

theorem core_pass (k : Ring G x z) (cyc : Blink.Cyclic G z)
    (t : ∀ s, Input G x z (K s) (P s)) (m : RimTest K c)
    (a : G.Adj u v) (b : G.Adj v w) (d : G.Adj w u)
    (bad : orientation (fieldSum x P c) u v w = 0) : u ≠ x ∧ v ≠ x ∧ w ≠ x := by
  have rot : ∀ i j l : Trit, i + j + l = 0 → i - j = 0 → j - l = 0 ∧ l - i = 0 :=
    by decide +kernel
  obtain ⟨r,s⟩ := rot _ _ _ (preserves k cyc t c a b d) bad
  exact ⟨fun h => rim_pass k cyc t m (h ▸ a) b (h ▸ d) (h ▸ bad),
    fun h => rim_pass k cyc t m (h ▸ b) d (h ▸ a) (h ▸ r),
    fun h => rim_pass k cyc t m (h ▸ d) a (h ▸ b) (h ▸ s)⟩

theorem factors (k : Ring G x z) (cyc : Blink.Cyclic G z)
    (t : ∀ s, Input G x z (K s) (P s)) (c : I → Trit) :
    Regular G (fieldSum x P c) ↔ RimTest K c ∧ Safe (holeAt G x) P c := by
  constructor
  · intro h
    constructor
    · intro i
      rw [← rim_read k t]
      exact h (k.center i) (k.rim i) (k.center _).symm
    intro i j l a b d
    rw [← outer_read P c a.1 b.1 d.1]
    exact h a.2.2 b.2.2 d.2.2
  rintro ⟨m,e⟩ i j l a b d y
  obtain ⟨u,v,w⟩ := core_pass k cyc t m a b d y
  rw [outer_read P c u v w] at y
  exact e ⟨u,v,a⟩ ⟨v,w,b⟩ ⟨w,u,d⟩ y


end
end FourColor.Augment.Local.Port.Vertex.Tally.Triad
