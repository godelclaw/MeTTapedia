import MettapediaFourColor.LocalPortTrailLines

/-!
# Exact geometric representations of complete two-phase repairs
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

variable {w : Fin k → Ink} {a b : Ink}

/-- A test using just old components, the desired rim and paths in H. -/
def Draw (H : SimpleGraph W) (p : W → Ink) (z : Fin k → W) (w : Fin k → Ink) :=
  ∃ a b, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ Guide H z p a b w

theorem two (disk : PlanarCuts H z) (ok : Vertex.Proper H p) :
    Draw H p z w ↔ ∃ r, Cube.Two H p r ∧ r ∘ z = w := by
  constructor
  · rintro ⟨a,b,na,nb,d,g⟩
    obtain ⟨q,r,f,s,v⟩ := (guide disk ok na nb d).mp g
    exact ⟨r,⟨a,b,q,f,s⟩,v⟩
  rintro ⟨r,⟨a,b,q,f,s⟩,v⟩
  by_cases d : a = b
  · subst b
    obtain ⟨c,nz,d⟩ := (show ∀ a : Ink, ∃ c : Ink, c ≠ 0 ∧ a ≠ c by decide +kernel) a
    refine ⟨a,c,f.1,nz,d,(guide disk ok f.1 nz d).mpr
      ⟨r,r,⟨f.1,s.2.1,?_⟩,⟨nz,s.2.1,fun _ => .inl rfl⟩,v⟩⟩
    intro i
    exact (show ∀ x y z a : Ink, x = y ∨ x+a = y → y = z ∨ y+a = z →
      x = z ∨ x+a = z by decide +kernel) _ _ _ _ (f.2.2 i) (s.2.2 i)
  exact ⟨a,b,f.1,s.1,d,(guide disk ok f.1 s.1 d).mpr ⟨q,r,f,s,v⟩⟩

theorem legal [Finite W] (disk : PlanarCuts H z) (ok : Vertex.Proper H p)
    (worked : Draw H p z w) :
    ∃ r, Vertex.Route H p r ∧ Vertex.Proper H r ∧ r ∘ z = w := by
  obtain ⟨r,⟨_,_,_,f,s⟩,v⟩ := (two disk ok).mp worked
  exact ⟨r,(f.route ok).trans (s.route f.2.1),s.2.1,v⟩

theorem chosen {m : Fin k → F2} {c : Fin k → F2}
    (disk : Divides H z) (ok : Vertex.Proper H p)
    (na : a ≠ 0) (nb : b ≠ 0) (ne : a ≠ b)
    (s : Lines H z m c) (d : Consistent H p a b s.pin)
    {i j} (x : i ∈ jumps m) (y : j ∈ jumps m) (e : j ≠ i) (f : j ≠ s.mate i) :
    between i (s.mate i) j ↔ between i (s.mate i) (s.mate j) := by
  obtain ⟨q,_,h⟩ := assign ok na nb ne d
  exact (s.collate (u := bit b ∘ q) fun _ _ g => h g).2.planar disk x y e f

end
end FourColor.Augment.Local.Port.Vertex.Trail
