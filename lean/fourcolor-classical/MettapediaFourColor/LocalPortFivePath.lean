import MettapediaFourColor.LocalPortFiveJump

/-!
# Coordinating exchanges through arbitrary chains of pentagons

Every reachable destination preserves the other holes. The destinations
for all holes may be chosen at once. The proof constructs a single
field in the initial orbit and keeps the original minimum.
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

variable [G.LocallyFinite]

def links (G : SimpleGraph W) [G.LocallyFinite] (s : Finset W) : SimpleGraph W where
  Adj i j := i ≠ j ∧ i ∈ s ∧ j ∈ s ∧
    (G.Adj i j ∨ ∃ h, G.degree h = 5 ∧ G.Adj h i ∧ G.Adj h j)
  symm := by
    constructor
    rintro i j ⟨ne,a,b,e | ⟨k,f,e,g⟩⟩
    · exact ⟨ne.symm,b,a,.inl e.symm⟩
    exact ⟨ne.symm,b,a,.inr ⟨k,f,g,e⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

variable [Finite W] [DecidableEq W]

theorem Best.pair (b : Best G s p (insert x u) q) (out : x ∉ u)
    (d : Triple.Atlas R) (five : ∀ j ∈ s, G.degree j = 5)
    (adj : (links G s).Adj x y) :
    y ∉ u ∧ ∃ r, Vertex.Route (erase G (· ∈ s)) q r ∧ Best G s p (insert y u) r := by
  obtain ⟨xy,hx,hy,e | ⟨h,deg,e,j⟩⟩ := adj
  · exact b.forward out d (five _ hx) e hy
  obtain ⟨z,m,a⟩ := b.jump out d five (h := h) (by omega) e {y}
    (by simpa using xy) (Finset.singleton_subset_iff.mpr hy)
    (fun i mi => (Finset.mem_singleton.mp mi).symm ▸ j) (by simp [deg])
  rwa [Finset.mem_singleton.mp m] at a

theorem Best.triad (b : Best G s p (insert x u) q) (out : x ∉ u)
    (d : Triple.Atlas R) (five : ∀ j ∈ s, G.degree j = 5)
    {z : W} (hy : y ∈ s) (hz : z ∈ s) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (deg : G.degree h = 6) (hx : G.Adj h x) (ay : G.Adj h y) (az : G.Adj h z) :
    ∃ v, (v = y ∨ v = z) ∧ v ∉ u ∧ ∃ r,
      Vertex.Route (erase G (· ∈ s)) q r ∧ Best G s p (insert v u) r := by
  have c : ({y,z} : Finset W) ⊆ s := by
    intro i mi
    simp only [Finset.mem_insert,Finset.mem_singleton] at mi
    rcases mi with rfl|rfl <;> assumption
  have edges (v : W) (m : v ∈ ({y,z} : Finset W)) : G.Adj h v := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl <;> assumption
  simpa only [Finset.mem_insert,Finset.mem_singleton] using b.jump out d five
    deg.le hx {y,z} (by simp [xy,xz]) c edges (by simp [deg,yz])

theorem Best.path (b : Best G s p (insert x u) q) (out : x ∉ u)
    (d : Triple.Atlas R) (five : ∀ j ∈ s, G.degree j = 5)
    (walk : (links G s).Reachable x y) :
    y ∉ u ∧ ∃ r, Vertex.Route (erase G (· ∈ s)) q r ∧ Best G s p (insert y u) r := by
  rw [reachable_iff_reflTransGen] at walk
  induction walk with
  | refl => exact ⟨out,q,.refl,b⟩
  | tail _ e ih =>
    obtain ⟨a,w,l,c⟩ := ih
    obtain ⟨m,v,k,z⟩ := c.pair a d five e
    exact ⟨m,v,l.trans k,z⟩

theorem Best.reroute (b : Best G s p (t ∪ u) q) (dis : Disjoint t u)
    (d : Triple.Atlas R) (five : ∀ j ∈ s, G.degree j = 5)
    (f : W → W) (paths : ∀ x ∈ t, (links G s).Reachable x (f x)) :
    ∃ r, Vertex.Route (erase G (· ∈ s)) q r ∧ Best G s p (t.image f ∪ u) r := by
  induction t using Finset.induction_on generalizing q u with
  | empty => exact ⟨q,.refl,by simpa using b⟩
  | @insert x t out ih =>
    rw [Finset.insert_union] at b
    rw [Finset.disjoint_insert_left] at dis
    have away : x ∉ t ∪ u := by simp [out,dis.1]
    obtain ⟨m,v,k,c⟩ := b.path away d five (paths x (Finset.mem_insert_self _ _))
    have nt : f x ∉ t := fun z => m (Finset.mem_union.mpr (.inl z))
    rw [← Finset.union_insert] at c
    obtain ⟨z,a,e⟩ := ih c (Finset.disjoint_insert_right.mpr ⟨nt,dis.2⟩)
      (fun i mi => paths i (Finset.mem_insert_of_mem mi))
    rw [Finset.image_insert,Finset.insert_union,← Finset.union_insert]
    exact ⟨z,k.trans a,e⟩

theorem Best.all_paths (b : Best G s p t q)
    (d : Triple.Atlas R) (five : ∀ j ∈ s, G.degree j = 5)
    (f : W → W) (paths : ∀ x ∈ t, (links G s).Reachable x (f x)) :
    ∃ r, Vertex.Route (erase G (· ∈ s)) q r ∧ Best G s p (t.image f) r := by
  have h : Best G s p (t ∪ ∅) q := by simpa
  simpa using h.reroute (by simp) d five f paths

end
end FourColor.Augment.Local.Port.Dual.Moment.Pentads
