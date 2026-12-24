import MettapediaFourColor.LocalPortMomentMass

/-!
# The least forced set when copying a second field

The old field has one bad edge. At each vertex a proposed new
colour is available. If we use it, any neighbour still wearing
that colour must change too. Follow all such directed edges.
A collision inside the forced set is the exact obstruction to
using the proposal from this end of the bad edge.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Push
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
attribute [local instance] Classical.propDecidable
variable {W : Type} {G : SimpleGraph W} {p q r : W → Ink} {x y u v : W}

def Arrow (G : SimpleGraph W) (p q : W → Ink) (x y : W) :=
  G.Adj x y ∧ q x = p y

abbrev From (G : SimpleGraph W) (p q : W → Ink) :=
  Relation.ReflTransGen (Arrow G p q)

def Safe (G : SimpleGraph W) (p q : W → Ink) (x : W) :=
  ∀ ⦃i j⦄, G.Adj i j → From G p q x i → From G p q x j → q i ≠ q j

def patch (G : SimpleGraph W) (p q : W → Ink) (x i : W) :=
  if From G p q x i then q i else p i

def Mix (p q r : W → Ink) := ∀ i, r i = p i ∨ r i = q i

theorem forced (ok : Vertex.Proper G r) (m : Mix p q r) (at_x : r x = q x)
    (path : From G p q x u) : r u = q u := by
  induction path with
  | refl => exact at_x
  | tail h a ih =>
    exact (m _).resolve_left (fun eq => ok a.1 (ih.trans (a.2.trans eq.symm)))

theorem necessary (ok : Vertex.Proper G r) (m : Mix p q r) (at_x : r x = q x) :
    Safe G p q x := by
  intro i j e a b h
  exact ok e ((forced ok m at_x a).trans (h.trans (forced ok m at_x b).symm))

theorem crosses (i : From G p q x u) (j : ¬From G p q x v) (e : G.Adj u v) :
    q u ≠ p v := fun eq => j (Relation.ReflTransGen.tail i ⟨e,eq⟩)

theorem restore (d : Defect G x y p) (ok : Safe G p q x) :
    Vertex.Proper G (patch G p q x) := by
  intro i j e
  unfold patch
  split_ifs with a b b
  · exact ok e a b
  · exact crosses a b e
  · exact (crosses b a e.symm).symm
  intro h
  rcases d.2 e h with ⟨rfl,_⟩|⟨_,rfl⟩
  · exact a .refl
  · exact b .refl

theorem from_end (d : Defect G x y p) :
    (∃ r, Vertex.Proper G r ∧ Mix p q r ∧ r x = q x) ↔ Safe G p q x := by
  constructor
  · rintro ⟨r,h,m,k⟩
    exact necessary h m k
  intro h
  refine ⟨_,restore d h,fun i => ?_,by unfold patch; exact ite_eq_left Relation.ReflTransGen.refl⟩
  unfold patch
  split
  · exact .inr rfl
  exact .inl rfl

theorem reverse_gap (d : Defect G x y p) : Defect G y x p :=
  ⟨d.1.symm,fun _ _ e h => (d.2 e h).symm⟩

theorem mix_iff (d : Defect G x y p) (e : G.Adj x y) :
    (∃ r, Vertex.Proper G r ∧ Mix p q r) ↔ Safe G p q x ∨ Safe G p q y := by
  constructor
  · rintro ⟨r,ok,m⟩
    rcases m x with a|b
    · have h := (m y).resolve_left (fun b => ok e (a.trans (d.1.trans b.symm)))
      exact .inr (necessary ok m h)
    exact .inl (necessary ok m b)
  rintro (h|h)
  · obtain ⟨r,t,m,_⟩ := (from_end d).mpr h
    exact ⟨r,t,m⟩
  obtain ⟨r,t,m,_⟩ := (from_end (reverse_gap d)).mpr h
  exact ⟨r,t,m⟩

/-- Two single defects have an exact compatibility test. The marks
may touch. Both paths must reach the ends of the second mark from
the same end of the first one to prevent that choice. -/
theorem copy_iff (d : Defect G x y p) (e : G.Adj x y)
    (other : Defect G u v q) (f : G.Adj u v) :
    (∃ r, Vertex.Proper G r ∧ Mix p q r) ↔
      ¬((From G p q x u ∧ From G p q x v) ∧ (From G p q y u ∧ From G p q y v)) := by
  have one (w) : Safe G p q w ↔ ¬ (From G p q w u ∧ From G p q w v) := by
    constructor
    · exact fun h k => h f k.1 k.2 other.1
    intro no i j a b c eq
    rcases other.2 a eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact no ⟨b,c⟩
    exact no ⟨c,b⟩
  rw [mix_iff d e,one,one]
  tauto

end
end FourColor.Augment.Local.Port.Dual.Moment.Push
