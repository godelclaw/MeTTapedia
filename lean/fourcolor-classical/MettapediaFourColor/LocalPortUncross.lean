import MettapediaFourColor.LocalPortVirtual

/-!
# Four cyclically ordered sites

Two alternating pairs of distinct colours have the same Klein
difference. If all four colours appear, at least one of the two
pairs is disconnected. One exchange then frees a colour on the
four sites. In particular, two forced chords cannot cross at a
colouring that uses all four colours on their ends.
-/
namespace FourColor.Augment.Local.Port.Dual
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {a : Ink}
  {k : ℕ} [NeZero k] {z : Fin k → W} {i j l r : Fin k}

namespace PlanarCuts


theorem uncross (d : PlanarCuts H z) (ok : Vertex.Proper H p)
    (ord : Ordered i j l r)
    (il : p (z i) ≠ p (z l)) (ij : p (z i) ≠ p (z j)) (jl : p (z j) ≠ p (z l))
    (same : p (z i) + p (z l) = p (z j) + p (z r)) :
    ¬(Vertex.chains H p (p (z i) + p (z l))).Reachable (z i) (z l) ∨
    ¬(Vertex.chains H p (p (z j) + p (z r))).Reachable (z j) (z r) := by
  by_contra! h
  have nz : p (z i) + p (z l) ≠ 0 := fun e => il ((ink_zero _ _).mp e)
  rw [← same] at h
  rcases Vertex.two_colours (d.ordered_join ok nz ord h.1 h.2) with e|e
  · exact ij e.symm
  exact jl (e.trans (by rw [← add_assoc,ink_twice,zero_add]))

theorem crossing_forced (d : PlanarCuts H z) (ok : Vertex.Proper H p)
    (ord : Ordered i j l r) (first : (Vertex.forced H p).Adj (z i) (z l))
    (second : (Vertex.forced H p).Adj (z j) (z r)) (path : Vertex.Route H p q) :
    q (z i) = q (z j) ∨ q (z j) = q (z l) ∨ q (z i) = q (z r) ∨ q (z r) = q (z l) := by
  by_contra! bad
  have same := (show ∀ x y v s : Ink, x ≠ v → y ≠ s →
      x ≠ y → y ≠ v → x ≠ s → s ≠ v → x + v = y + s by decide +kernel)
    _ _ _ _ (first _ path) (second _ path) bad.1 bad.2.1 bad.2.2.1 bad.2.2.2
  exact (d.uncross (Vertex.route_proper ok path) ord (first _ path)
    bad.1 bad.2.1 same).elim (fun no => no (Vertex.forced_chain first path rfl))
      (fun no => no (Vertex.forced_chain second path rfl))

theorem omit_four (d : PlanarCuts H z) (ok : Vertex.Proper H p) (ord : Ordered i j l r) :
    ∃ q, (q = p ∨ Vertex.Step H p q) ∧ ∃ x : Ink,
      q (z i) ≠ x ∧ q (z j) ≠ x ∧ q (z l) ≠ x ∧ q (z r) ≠ x := by
  by_cases spare : ∃ x : Ink, p (z i) ≠ x ∧ p (z j) ≠ x ∧ p (z l) ≠ x ∧ p (z r) ≠ x
  · exact ⟨_,.inl rfl,spare⟩
  have e := (show ∀ x y v s : Ink, (¬ ∃ t, x ≠ t ∧ y ≠ t ∧ v ≠ t ∧ s ≠ t) →
      x ≠ v ∧ x ≠ y ∧ y ≠ v ∧ x + v = y + s by decide +kernel) _ _ _ _ spare
  have change {u v : W} (ne : p u ≠ p v) (h : ¬(Vertex.chains H p (p u + p v)).Reachable u v) :
      ∃ q, Vertex.Step H p q ∧ q u = q v := by
    have nz : p u + p v ≠ 0 := fun zero => ne ((ink_zero _ _).mp zero)
    refine ⟨Vertex.flip H p (p u + p v) u,⟨_,nz,u,rfl⟩,?_⟩
    rw [Vertex.flip,Vertex.flip,ite_eq_left Reachable.rfl,ite_eq_right h,
      ← add_assoc,ink_twice,zero_add]
  have unused := (show ∀ x y v s : Ink, x = v ∨ y = s →
    ∃ t, x ≠ t ∧ y ≠ t ∧ v ≠ t ∧ s ≠ t by decide +kernel)
  rcases d.uncross ok ord e.1 e.2.1 e.2.2.1 e.2.2.2 with a|a
  · obtain ⟨q,h,b⟩ := change e.1 a
    exact ⟨q,.inr h,unused _ _ _ _ (.inl b)⟩
  obtain ⟨q,h,b⟩ := change (by
    intro eq
    apply e.1
    apply (ink_zero _ _).mp
    rw [e.2.2.2,eq,ink_twice]) a
  exact ⟨q,.inr h,unused _ _ _ _ (.inr b)⟩

end PlanarCuts


end
end FourColor.Augment.Local.Port.Dual
