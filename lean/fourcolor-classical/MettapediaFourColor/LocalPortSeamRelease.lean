import MettapediaFourColor.LocalPortSeamFinish
import MettapediaFourColor.LocalPortSeamSplit

/-!
# Opening a pentagon inside five hexagons

Starting in any actual exterior colouring, change whole two-colour
components and simultaneously colour the five petals. The centre
remains open. No particular choice of the outside colouring is needed.
-/
namespace FourColor.Augment.Local.Port.Dual.RingWalk
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
open Crown
variable {u v : Word 5}
private theorem plain {a : Ink} (h : ¬ Mark a) (e : a ≠ ink 0) : a = ink 1 :=
  (show ∀ x : Ink, ¬ Mark x → x ≠ ink 0 → x = ink 1 by decide +kernel) _ h e

private theorem close1 (b : Locked (band 00001) v) : False := by
  obtain ⟨r,l,g⟩ := b.setTo (band 00022) (by decide +kernel)
  have f : r 3 = ink 2 := g 3 (by decide +kernel)
  have h : r 4 = ink 2 := g 4 (by decide +kernel)
  have ⟨a,c,d⟩ := long_clear l
  apply l.out close_long _ (by decide +kernel)
  rw [word_eq r,plain a (l.valid 0).1,plain c (l.valid 1).1,plain d (l.valid 2).1,f,h]
  decide +kernel

private theorem close2 (b : Locked (band 00011) v) : False := by
  obtain ⟨r,l,g⟩ := b.setTo (band 00203) (by decide +kernel)
  have f : r 2 = ink 2 := g 2 (by decide +kernel)
  have h : r 4 = ink 3 := g 4 (by decide +kernel)
  have ⟨a,c,d⟩ := short_clear l
  have z : r 3 = ink 0 :=
    (show ∀ x : Ink, ¬ Mark x → x ≠ ink 1 → x = ink 0 by decide +kernel) _
      d (l.valid 3).1
  apply l.out close_short _ (by decide +kernel)
  rw [word_eq r,plain a (l.valid 0).1,plain c (l.valid 1).1,f,z,h]
  decide +kernel

private theorem close3 (b : Locked (band 00101) v) : False := by
  obtain ⟨r,l,g⟩ := b.setTo (band 02222) (by decide +kernel)
  have a : r 1 = ink 2 := g 1 (by decide +kernel)
  have c : r 2 = ink 2 := g 2 (by decide +kernel)
  have d : r 3 = ink 2 := g 3 (by decide +kernel)
  have f : r 4 = ink 2 := g 4 (by decide +kernel)
  by_cases marked : Mark (r 0)
  · obtain ⟨s,t,e,h⟩ := l.steer (by decide +kernel) (band 02323) (by decide +kernel)
    have m := (e 0).mpr marked
    have s1 : s 1 = ink 2 := h 1 (by decide +kernel)
    have s2 : s 2 = ink 3 := h 2 (by decide +kernel)
    have s3 : s 3 = ink 2 := h 3 (by decide +kernel)
    have s4 : s 4 = ink 3 := h 4 (by decide +kernel)
    apply t.denies (x := band 13232)
    rw [word_eq s,s1,s2,s3,s4]
    rcases m with y|y <;> rw [y] <;> decide +kernel
  apply l.out close_four _ (by decide +kernel)
  rw [word_eq r,plain marked (l.valid 0).1,a,c,d,f]
  decide +kernel

theorem unlocked (b : Locked u v) : False := by
  obtain ⟨m,e,t,l⟩ := b.shape
  simp only [shapes,List.mem_cons,List.not_mem_nil,or_false] at e
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact close1 l
  · exact close2 l
  · exact long_tie l
  · exact close3 l
  · exact single_tie l (.inl rfl)
  · exact split_ties l
  · exact single_tie l (by right; left; rfl)
  · exact single_tie l (by right; right; left; rfl)
  · exact single_tie l (by right; right; right; left; rfl)
  exact single_tie l (by right; right; right; right; rfl)

/-- A sequence of exterior switches realizes all five petals at once. -/
theorem release {W : Type} [Finite W] {H : SimpleGraph W} {p : W → Ink}
    {z : Fin 10 → W} (disk : Divides H z) (rim : ∀ i, H.Adj (z i) (z (i + 1)))
    (ok : Vertex.Proper H p) :
    ∃ q, Vertex.Route H p q ∧ ∃ x : Word 5, Petals (q ∘ z) x := by
  obtain ⟨q,e,t⟩ := tight_start (n := 5) disk rim ok
  by_contra! h
  exact unlocked (.ofField t (fun _ f => h _ (e.trans f)))

end
end FourColor.Augment.Local.Port.Dual.RingWalk
