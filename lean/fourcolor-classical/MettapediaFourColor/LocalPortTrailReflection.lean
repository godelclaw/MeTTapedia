import MettapediaFourColor.LocalPortTrailRepair

/-!
# Reading both shores from triangle parity alone
-/
namespace FourColor.Augment.Local.Port.Vertex.Trail
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open Port.Dual Dual.Moment RimWord
open Crown (ink)
open Wheel.Parallel.Ternary.ThreeFives.Diameter
open Chamber.Layer
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {k : ℕ} [NeZero k] {z : Fin k → W}

variable {v t y : W → F2} {i j : Fin k}

/-- Read the mark on the indicated side when a triangle edge goes across. -/
def stamp (d : F2) (x y : Ink) : F2 :=
  if x.1 = y.1 then 0 else if x.1 = d then x.2 else y.2

theorem census (int : Contour.Integrates H) (ring : ∀ i, H.Adj (z i) (z (i + 1)))
    (f : W → Ink) (rep : ∀ ⦃i j k⦄, H.Adj i j → H.Adj j k → H.Adj k i →
      f i = f j ∨ f j = f k ∨ f k = f i) (d : F2) :
    ∑ i, stamp d (f (z i)) (f (z (i+1))) = 0 := by
  let e (x y) := stamp d (f x) (f y)
  have sym (x y) : e x y = e y x :=
    (show ∀ d : F2, ∀ x y, stamp d x y = stamp d y x by decide +kernel) _ _ _
  have flat : Contour.Flat H e := by
    intro x y w a b c
    exact (show ∀ d : F2, ∀ x y z, x = y ∨ y = z ∨ z = x →
      stamp d x y + (stamp d y z + stamp d z x) = 0 by decide +kernel) _ _ _ _ (rep a b c)
  obtain ⟨u,read⟩ := int _ sym flat
  have rot : ∑ i, u (z (i+1)) = ∑ i, u (z i) :=
    Equiv.sum_comp (Equiv.addRight (1 : Fin k)) (fun i => u (z i))
  have eq := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => read (ring i))
  rw [Finset.sum_add_distrib,rot] at eq
  exact eq.symm.trans ((show ∀ b : F2, b+b = 0 by decide +kernel) _)

theorem read_shores (int : Contour.Integrates H) (ring : ∀ i, H.Adj (z i) (z (i + 1)))
    (ne : i ≠ j) (tag : ∀ r, t (z r) ≠ 0 ↔ between i j r)
    (u : Barrier.respects H y t) (w : Barrier.respects H y v) :
    v (z i) = v (z (j+1)) ∧ v (z (i+1)) = v (z j) := by
  let f (x) : Ink := (t x,v x)
  have flat {a b} (e : H.Adj a b) (eq : y a = y b) :
      f a = f b := Prod.ext (u e eq) (w e eq)
  have rep ⦃a b c⦄ (ab : H.Adj a b) (bc : H.Adj b c) (ca : H.Adj c a) :
      f a = f b ∨ f b = f c ∨ f c = f a := by
    rcases (show ∀ x y z : F2, x = y ∨ y = z ∨ z = x by decide +kernel)
      (y a) (y b) (y c) with e|e|e
    · exact .inl (flat ab e)
    · exact .inr (.inl (flat bc e))
    exact .inr (.inr (flat ca e))
  have cuts := shore_jumps (t := t ∘ z) ne tag
  have eq (d) : stamp d (f (z i)) (f (z (i+1))) + stamp d (f (z j)) (f (z (j+1))) = 0 := by
    have e := census int ring f rep d
    rw [← Finset.sum_subset (Finset.subset_univ ({i,j} : Finset (Fin k))) ?_,
      Finset.sum_pair ne] at e
    · exact e
    intro a _ off
    have same : t (z a) = t (z (a+1)) := by
      by_contra miss
      exact off (by simpa only [Finset.mem_insert,Finset.mem_singleton] using (cuts a).mp miss)
    exact ite_eq_left same
  obtain ⟨a,b⟩ := shore_sides (t := t ∘ z) ne tag
  exact (show ∀ x y z w : Ink, x.1 ≠ y.1 → x.1 = w.1 → y.1 = z.1 →
    (∀ d, stamp d x y + stamp d z w = 0) → x.2 = w.2 ∧ y.2 = z.2 by decide +kernel)
    (f (z i)) (f (z (i+1))) (f (z j)) (f (z (j+1))) ((cuts i).mpr (.inl rfl)) a b eq

theorem plane (int : Contour.Integrates H) (ring : ∀ i, H.Adj (z i) (z (i + 1)))
    (disk : Divides H z) : PlanarCuts H z := by
  refine ⟨ring,disk,?_⟩
  rintro p a i j n ⟨t,u,v⟩ s h
  exact read_shores (y := bit a ∘ p) int ring n v u h

end
end FourColor.Augment.Local.Port.Vertex.Trail
