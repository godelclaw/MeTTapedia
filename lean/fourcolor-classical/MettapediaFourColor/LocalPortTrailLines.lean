import MettapediaFourColor.LocalPortTrailLast

/-!
# One simple path per requested change, with no colours on unused vertices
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

variable {a b : Ink} {w : Fin k → Ink} {m : Fin k → F2}

/-- On an oriented pair of gaps i and j, the path starts at i
and goes to j+1. Reversing the pair gives the other path. -/
structure Lines (H : SimpleGraph W) (z : Fin k → W) (m c : Fin k → F2)
    extends Pairing m where
  turns : ∀ i, i ∈ jumps m → c i ≠ c (i+1)
  path : ∀ i, i ∈ jumps m → H.Path (z i) (z (mate i + 1))

def Lines.pin {c : Fin k → F2} (s : Lines H z m c) (x : W) (v : F2) :=
  ∃ i, (z i = x ∨ ∃ e : i ∈ jumps m, x ∈ (s.path i e).val.support) ∧ c i = v

theorem lines {u : W → F2} (disk : Divides H z) (cl : Closed H z u m) :
    ∃ s : Lines H z m (u ∘ z), ∀ i v, s.pin i v → u i = v := by
  obtain ⟨P,d⟩ := pairing disk cl
  choose path test using fun i h => path_of_link (d i h).2.1
  refine ⟨⟨P,fun i h => (d i h).1,path⟩,?_⟩
  rintro _ _ ⟨i,(rfl|⟨e,g⟩),rfl⟩
  · rfl
  exact test _ e _ g

theorem Lines.collate {u : W → F2} {c : Fin k → F2} (s : Lines H z m c)
    (test : ∀ i v, s.pin i v → u i = v) :
    (∀ i, u (z i) = c i) ∧ Carries s.toPairing H z u := by
  have read (i) : u (z i) = c i := test _ _ ⟨i,.inl rfl,rfl⟩
  have link (i) (e : i ∈ jumps m) :
      (graph H u).Reachable (z i) (z (s.mate i + 1)) :=
    link_of_path (s.path i e).val (a := c i) fun x hx => test _ _ ⟨i,.inr ⟨e,hx⟩,rfl⟩
  refine ⟨read,?_⟩
  intro i e
  have alt : s.mate i ∈ jumps m := by
    rw [← s.active,s.inverse]
    exact ((s.active i).mpr e).symm
  have v := link _ alt
  rw [s.inverse] at v
  refine ⟨?_,link i e,v.symm⟩
  rw [read,read]
  exact s.turns _ e

def Guide (H : SimpleGraph W) (z : Fin k → W) (p : W → Ink) (a b : Ink)
    (w : Fin k → Ink) :=
  ∃ s : Lines H z (flipBit p z w a) (bit b ∘ w), Consistent H p a b s.pin

theorem guide (disk : PlanarCuts H z) (ok : Vertex.Proper H p)
    (na : a ≠ 0) (nb : b ≠ 0) (ne : a ≠ b) :
    Guide H z p a b w ↔
      ∃ q r, Cube.Phase H p q a ∧ Cube.Phase H q r b ∧ r ∘ z = w := by
  constructor
  · rintro ⟨s,t⟩
    obtain ⟨q,f,g⟩ := assign ok na nb ne t
    obtain ⟨hit,d⟩ := s.collate (u := bit b ∘ q) fun _ _ h => g h
    obtain ⟨r,l,v⟩ := (can_finish disk ne nb f).mpr ⟨on_rim.mpr hit,d.closed⟩
    exact ⟨q,r,f,l,v⟩
  rintro ⟨q,r,f,l,v⟩
  obtain ⟨h,cl⟩ := (can_finish disk ne nb f).mp ⟨r,l,v⟩
  have e : bit b ∘ w = bit b ∘ q ∘ z := (funext (on_rim.mp h)).symm
  obtain ⟨s,d⟩ := lines disk.divides cl
  unfold Guide
  rw [e]
  exact ⟨s,consistent nb ok f fun _ _ t => d _ _ t⟩

end
end FourColor.Augment.Local.Port.Vertex.Trail
