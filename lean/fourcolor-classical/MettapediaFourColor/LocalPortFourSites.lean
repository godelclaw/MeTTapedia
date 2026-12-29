import MettapediaFourColor.LocalPortFiveSend

/-!
# Freeing a colour on four cyclically ordered positions

Use at most one exchange. In the only difficult case all four
colours are distinct. If a single switch cannot release any colour,
both alternating pairs are connected, contradicting separation.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Pentads
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap EvenWheelBoundaryReading
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {W : Type} {G : SimpleGraph W} {R : Data G}
  {t s u : Finset W} {h x y : W} {p q r : W → Ink}

def CrossTest {n : ℕ} [NeZero n] (l : Fin 4 → Fin n) :=
  l 0 + 1 = l 1 ∧ ∀ j, j ≠ l 0 →
    (between (l 0) j (l 0) ↔ between (l 0) j (l 2)) →
    ¬ (between (l 0) j (l 1) ↔ between (l 0) j (l 3))

theorem release {n : ℕ} [NeZero n] {z : Fin n → W} (disk : Divides G z)
    (l : Fin 4 → Fin n) (test : CrossTest l) (p : W → Ink) :
    ∃ r, (p = r ∨ Vertex.Step G p r) ∧ ∃ c, ∀ i, r (z (l i)) ≠ c := by
  by_contra fail
  let f := z ∘ l
  have covers (r) (h : p = r ∨ Vertex.Step G p r) :
      Function.Surjective (r ∘ f) := by
    intro c
    by_contra miss
    exact fail ⟨r,h,c,fun i e => miss ⟨i,e⟩⟩
  have inv : Function.Injective (p ∘ f) :=
    ((Fintype.bijective_iff_surjective_and_card _).mpr
      ⟨covers p (.inl rfl),by decide +kernel⟩).1
  let a := p (f 0) + p (f 2)
  have link (i j : Fin 4) (ij : i ≠ j) :
      (Vertex.chains G p (p (f i) + p (f j))).Reachable (f i) (f j) := by
    let b := p (f i) + p (f j)
    have nz : b ≠ 0 := fun h => ij (inv ((ink_zero _ _).mp h))
    obtain ⟨v,e⟩ := covers (Vertex.flip G p b (f i))
      (.inr ⟨b,nz,f i,rfl⟩) (p (f i))
    rw [Function.comp_apply,Vertex.flip] at e
    split at e
    · next reach =>
        have same : v = j := by
          apply inv
          change p (f v) = p (f j)
          exact (show ∀ x y z : Ink, x + (y+z) = y → x = z by decide +kernel) _ _ _ e
        rw [same] at reach
        exact reach
    next no =>
      have same : v = i := inv e
      rw [same] at no
      exact False.elim (no .rfl)
  have s (i j : Fin 4) (n : i ≠ j) : p (f i) ≠ p (f j) := fun e => n (inv e)
  have colors : a = p (f 1) + p (f 3) ∧ bit a (p (f 0)) ≠ bit a (p (f 1)) :=
    (show ∀ i j k l : Ink, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      i+k = j+l ∧ bit (i+k) i ≠ bit (i+k) j by decide +kernel) _ _ _ _
      (s 0 1 (by decide)) (s 0 2 (by decide)) (s 0 3 (by decide))
      (s 1 2 (by decide)) (s 1 3 (by decide)) (s 2 3 (by decide))
  have turn : Turn (p ∘ z) a (l 0) := by
    change bit a (p (z (l 0))) ≠ bit a (p (z (l 0+1)))
    rw [test.1]
    exact colors.2
  obtain ⟨j,ne,_,cut⟩ := disk p a (l 0) turn
  have b := link 1 3 (by decide)
  rw [← colors.1] at b
  exact test.2 j ne (cut.fixed (link 0 2 (by decide))) (cut.fixed b)

def rest (i : Fin 6) : Fin 4 → Fin 6 :=
  ![![2,3,4,5], ![2,3,4,5], ![3,4,5,1], ![1,2,4,5], ![1,2,3,5], ![1,2,3,4]] i

theorem rest_test : ∀ i : Fin 6, i ≠ 0 → CrossTest (rest i) ∧
    ∀ j, j = 0 ∨ j = i ∨ ∃ k, rest i k = j := by
  unfold CrossTest
  decide +kernel

theorem release_six {z : Fin 6 → W} (disk : Divides G z)
    (i : Fin 6) (ne : i ≠ 0) (p : W → Ink) :
    ∃ r, (p = r ∨ Vertex.Step G p r) ∧
      ∃ c, ∀ j, r (z j) = c → j = 0 ∨ j = i := by
  obtain ⟨t,cov⟩ := rest_test i ne
  obtain ⟨r,m,c,h⟩ := release disk _ t p
  refine ⟨r,m,c,fun j e => ?_⟩
  rcases cov j with a|a|⟨k,rfl⟩
  · exact .inl a
  · exact .inr a
  exact (h k e).elim

end
end FourColor.Augment.Local.Port.Dual.Moment.Pentads
