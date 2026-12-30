import MettapediaFourColor.LocalPortBlinkStart
import MettapediaFourColor.LocalPortFiveAdjacent

/-!
# From an arbitrary exterior field to the single hexagonal hole
-/
namespace FourColor.Augment.Local.Port.Vertex.Tally.Blink
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open Port.Dual Binary.Restore
variable {W : Type} {G : SimpleGraph W} {x y u v : W} {p q : W → Ink}
  {a b c d t : Ink} {z : Fin 5 → W} {S : Finset (W → Ink)} {i : Fin 5}
variable {n : ℕ} {r : W → Ink}
variable {w : Fin 5 → W}
open Port.Dual.Moment
variable [G.LocallyFinite] {R : Data G} {h : W} {b6 : Fin 6 → W}
open RimWord Triangle
variable {v7 : Fin 7 → W} {P : (W → Ink) → Prop}

/- If the zeroth neighbour is absent, four other neighbours are all
that have to be avoided. The separating bit still works on any
further deletion, and every switch takes place in the given class. -/
omit [G.LocallyFinite] in
theorem fill_one [Finite W] {I : W → Prop} (r : RimAt R x z)
    (div : Divides (holeAt G x) z) (m : I (z 0))
    (ok : Vertex.Proper (erase G (fun i => i = x ∨ I i)) p) :
    ∃ q, Vertex.Route (erase G (fun i => i = x ∨ I i)) p q ∧ Vertex.Proper (erase G I) q := by
  classical
  let H := erase G (fun i => i = x ∨ I i)
  have short : Divides H z := by
    intro w a i turn
    obtain ⟨j,n,u,g,v,k⟩ := div w a i turn
    refine ⟨j,n,u,g,?_,k⟩
    intro a b edge same
    exact v ⟨fun h => edge.1 (.inl h),fun h => edge.2.1 (.inl h),edge.2.2⟩ same
  have miss := Pentads.no_four (p := p) short
  unfold Vertex.Covers Function.Surjective at miss
  push Not at miss
  obtain ⟨w,path,c,gone⟩ := miss
  have out := Vertex.route_proper ok path
  have safe {j} (e : (erase G I).Adj x j) :
      Function.update w x c x ≠ Function.update w x c j := by
    rw [Function.update_self,Function.update_of_ne e.2.2.symm.ne]
    obtain ⟨k,rfl⟩ := r.covers e.2.2
    have ne : k ≠ 0 := fun h => e.2.1 (h.symm ▸ m)
    obtain ⟨l,rfl⟩ := Fin.exists_succ_eq_of_ne_zero ne
    exact (gone l).symm
  refine ⟨_,
    path.trans (Moment.isolated (I := fun i => i = x ∨ I i) (u := x) (.inl rfl) w c),?_⟩
  intro i j e
  by_cases a : i = x
  · subst i; exact safe e
  by_cases b : j = x
  · subst j; exact (safe e.symm).symm
  rw [Function.update_of_ne a,Function.update_of_ne b]
  exact out ⟨fun h => h.elim a e.1,fun h => h.elim b e.2.1,e.2.2⟩

omit [G.LocallyFinite] in
theorem first_two [Finite W] (f : Moment.Triangle.Rows R x y h v7)
    (d₀ : Divides (holeAt G x) (Moment.Triangle.first y h v7))
    (d₁ : Divides (holeAt G y) (Moment.Triangle.second h x v7))
    (ok : Vertex.Proper (erase G (Moment.Triangle.inside x y h)) p) :
    ∃ q, Vertex.Route (erase G (Moment.Triangle.inside x y h)) p q ∧
      Vertex.Proper (holeAt G h) q := by
  obtain ⟨r,a,k⟩ := fill_one (I := fun i => i = y ∨ i = h) f.a d₀ (.inl rfl) ok
  obtain ⟨q,b,u⟩ := fill_one (I := (· = h)) f.b' d₁ rfl k
  exact ⟨q,a.trans (common (H := erase G (Moment.Triangle.inside x y h))
    (K := erase G (fun i => i = y ∨ i = h)) (fun _ _ e =>
    ⟨fun t => e.1 (.inr t),fun t => e.2.1 (.inr t),e.2.2⟩) k b),u⟩


end
end FourColor.Augment.Local.Port.Vertex.Tally.Blink
