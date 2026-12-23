import MettapediaFourColor.LocalPortVirtual

/-!
# Moving the repeated pair of a virtual pentagon

Write the colours in cyclic order as A B A C D. A chain from B to D
must exist. The complementary chain from the first A therefore
misses C. Flip this whole component to obtain a repetition at C
and the first site. This moves the starting position of the
repeated pair by three modulo five.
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


structure Pentagon (H : SimpleGraph W) (p : W → Ink) (z : Fin k → W)
    (s : Fin 5 → Fin k) : Prop where
  disk : PlanarCuts H z
  ok : Vertex.Proper H p
  order : FiveSites s
  full : Vertex.Covers H p (z ∘ s)

namespace Pentagon
variable {s : Fin 5 → Fin k} (b : Pentagon H p z s) {e : Fin 5}

def repeatAt (z : Fin k → W) (s : Fin 5 → Fin k) (p : W → Ink) (e : Fin 5) :=
  p (z (s e)) = p (z (s (e+2)))

include b

theorem side (e : Fin 5) : (Vertex.forced H p).Adj (z (s e)) (z (s (e+1))) :=
  b.disk.virtual_side b.ok b.order b.full e

theorem shift (path : Vertex.Route H p q) (pair : repeatAt z s q e) :
    ∃ r, Vertex.Step H q r ∧ repeatAt z s r (e+3) := by
  let w := q ∘ z ∘ s
  let A := w e
  let B := w (e+1)
  let C := w (e+3)
  let D := w (e+4)
  have xc : A ≠ C := by
    have link := b.side (e+2) q path
    rw [add_assoc] at link
    exact (show A = w (e+2) from pair).trans_ne link
  have data : (∀ i, w i = B → i = e+1) ∧ (∀ i, w i = D → i = e+4) ∧
      B+(A+C) = D ∧ C ≠ B ∧ C ≠ D := by
    have eq (i : Fin 5) : w (e+i) = ![A,B,A,C,D] i := by
      fin_cases i
      · exact congrArg w (add_zero e)
      · rfl
      · exact (show w e = w (e+2) from pair).symm
      all_goals rfl
    have onto : Function.Surjective ![A,B,A,C,D] := by
      intro c
      obtain ⟨i,h⟩ := b.full q path c
      exact ⟨i-e,by rw [← eq,add_sub_cancel];exact h⟩
    obtain ⟨y,d,t,v,u⟩ := (show ∀ x y v s : Ink, let q : Word 5 := ![x,y,x,v,s]
      Function.Surjective q → (∀ i, q i = y → i = 1) ∧ (∀ i, q i = s → i = 4) ∧
      y+(x+v) = s ∧ v ≠ y ∧ v ≠ s by decide +kernel) A B C D onto
    refine ⟨fun i h => ?_,fun i h => ?_,t,v,u⟩
    · have r := y (i-e) (by rw [← eq,add_sub_cancel];exact h)
      rw [← r,add_sub_cancel]
    have r := d (i-e) (by rw [← eq,add_sub_cancel];exact h)
    rw [← r,add_sub_cancel]
  obtain ⟨alone,other,swap,cb,cd⟩ := data
  have nz : A+C ≠ 0 := mt (ink_zero _ _).mp xc
  obtain ⟨j,link,a⟩ := b.full.partner path alone nz
  have je := other j (a.trans swap)
  subst j
  let x := z (s e)
  have away : ¬ (Vertex.chains H q (A+C)).Reachable x (z (s (e+3))) := by
    intro join
    have ord := b.order (e+1) 0 (.inl rfl)
    rw [add_zero,add_assoc,add_assoc,add_assoc,show (1:Fin 5)+4 = 0 by decide,add_zero] at ord
    have both := b.disk.ordered_join (Vertex.route_proper b.ok path) nz ord join.symm link.symm
    rcases Vertex.two_colours both.symm with h|h
    · exact cd h
    exact cb (h.trans (by change D+(A+C) = B;rw [← swap,add_assoc,ink_twice,add_zero]))
  refine ⟨_,⟨A+C,nz,x,rfl⟩,?_⟩
  rw [repeatAt,add_assoc,show (3:Fin 5)+2 = 0 by decide,add_zero,Vertex.flip,
    ite_eq_right away,Vertex.flip,ite_eq_left Reachable.rfl]
  change C = A+(A+C)
  rw [← add_assoc,ink_twice,zero_add]

end Pentagon
end PlanarCuts

end
end FourColor.Augment.Local.Port.Dual
