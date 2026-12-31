import MettapediaFourColor.LocalPortPrismSwitch

/-!
# A permanent difference pins a pair of boundary vertices

Two unequal nonzero Klein increments on a disk that can never be
made equal must return to each other at their sum. Their orientations
are opposite across this split. Hence an end and a start coincide in
colour. That choice cannot change along any Kempe path. To merge the
two remaining colours would require switching just those colours,
leaving the coincidence intact.
-/
namespace FourColor.Augment.Local.Port.Dual.Prism
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {H : SimpleGraph W} {p q r : W → Ink} {n : ℕ} [NeZero n]
  {z : Fin n → W} {i j b c d e f : Fin n} {a : Ink}

def Tied (H : SimpleGraph W) (p : W → Ink) (x y : W) :=
  ∀ q, Vertex.Route H p q → q x = q y

theorem third_fixed {x y u : W} (step : Vertex.Step H p q) (ne : p x ≠ p y)
    (merge : q x = q y) (ux : p u ≠ p x) (uy : p u ≠ p y) : q u = p u := by
  obtain ⟨k,_,v,rfl⟩ := step
  unfold Vertex.flip at merge ⊢
  split
  · rename_i h
    have hu := Vertex.two_colours h
    have forbid {l r : W} (ul : p u ≠ p l) (ur : p u ≠ p r)
        (hit : (Vertex.chains H p k).Reachable v l) (eq : p l + k = p r) : False :=
      (show ∀ x y c a : Ink, (x = c ∨ x = c+a) → (y = c ∨ y = c+a) →
        x ≠ y → x ≠ y+a → False by decide +kernel) _ _ _ _ hu (Vertex.two_colours hit)
          ul (eq ▸ ur : p u ≠ p l + k)
    split_ifs at merge with l r r
    · exact (ne (add_right_cancel merge)).elim
    · exact (forbid ux uy l merge).elim
    · exact (forbid uy ux r merge.symm).elim
    exact (ne merge).elim
  rfl

variable [Finite W]

theorem Separate.ends (sep : Separate H z p i j) (disk : PlanarCuts H z)
    (rim : Rim H z) (ok : Vertex.Proper H p) :
    p (z (i + 1)) = p (z j) ∨ p (z (j + 1)) = p (z i) := by
  let k := gap z p i + gap z p j
  have nz : k ≠ 0 := (show ∀ x y : Ink, x ≠ y → x+y ≠ 0 by decide +kernel)
    _ _ (sep _ .refl)
  have act : gap z p i ≠ k :=
    (show ∀ x y : Ink, y ≠ 0 → x ≠ x+y by decide +kernel) _ _ (nonzero rim ok j)
  obtain ⟨m,read,_⟩ := disk.read (p := p) (a := k)
  have mark := turn rim ok nz act
  have forced : m i = j := by
    by_contra bad
    obtain ⟨q,path,h⟩ := request disk ok nz read mark
    have ji : j ≠ i := fun e => sep _ .refl (by rw [e])
    apply sep _ path.route
    rw [h]
    simpa [togglePair,ji,Ne.symm bad,k] using
      (show ∀ x y : Ink, x+(x+y) = y by decide +kernel) (gap z p i) (gap z p j)
  have diff := read.1.reversed i ((read.1.moved i).mpr mark)
  rw [forced] at diff
  exact (show ∀ x y u v : Ink, x ≠ y → u ≠ v → x+y ≠ u+v →
    bit (x+y+(u+v)) x ≠ bit (x+y+(u+v)) u → y = u ∨ v = x
      by decide +kernel) _ _ _ _ (ok (rim i)) (ok (rim j)) (sep _ .refl) diff

theorem Separate.pin (sep : Separate H z p i j) (disk : PlanarCuts H z)
    (rim : Rim H z) (ok : Vertex.Proper H p) (start : p (z (i + 1)) = p (z j)) :
    Tied H p (z (i + 1)) (z j) := by
  intro q reach
  induction reach with
  | refl => exact start
  | @tail x y before step ih =>
    have now : Separate H z y i j := fun r h => sep _ ((before.tail step).trans h)
    rcases now.ends disk rim (Vertex.route_proper ok (before.tail step)) with h|h
    · exact h
    have good := Vertex.route_proper ok before
    have ne : x (z (j + 1)) ≠ x (z i) := by
      intro merge
      apply sep _ before
      unfold gap
      rw [ih,merge,add_comm]
    have ji := (show x (z j) ≠ x (z i) by rw [← ih]; exact (good (rim i)).symm)
    have jj := good (rim j)
    rw [third_fixed step ne h (by rw [ih]; exact jj) (by rw [ih]; exact ji),
      third_fixed step ne h jj ji,ih]

theorem Separate.fixed_ends (sep : Separate H z p i j) (disk : PlanarCuts H z)
    (rim : Rim H z) (ok : Vertex.Proper H p) :
    Tied H p (z (i + 1)) (z j) ∨ Tied H p (z (j + 1)) (z i) :=
  (sep.ends disk rim ok).imp (sep.pin disk rim ok) (sep.symm.pin disk rim ok)

end
end FourColor.Augment.Local.Port.Dual.Prism
