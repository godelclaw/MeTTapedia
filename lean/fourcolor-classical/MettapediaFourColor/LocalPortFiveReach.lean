import MettapediaFourColor.LocalPortFivePath

/-!
# Neighbours accessible anywhere in a component

Move each hole to a neighbour of the same chosen vertex whenever
possible. All the demands must then fit the actual degree at that
vertex, even if the original holes were very far apart.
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

variable [G.LocallyFinite] [Finite W] [DecidableEq W]

def touches (G : SimpleGraph W) [G.LocallyFinite] (s : Finset W) (h x : W) :=
  ∃ y, (links G s).Reachable x y ∧ G.Adj h y

def demand (G : SimpleGraph W) [G.LocallyFinite] (s t : Finset W) (h : W) :=
  (t.filter (touches G s h)).card

theorem Best.same_size (b : Best G s p t q) (b' : Best G s p u r) : t.card = u.card :=
  le_antisymm (b.least _ b'.sub _ b'.reach b'.ok) (b'.least _ b.sub _ b.reach b.ok)

theorem Best.across (b : Best G s p t q) (d : Triple.Atlas R)
    (five : ∀ j ∈ s, G.degree j = 5) (h : W) :
    2 * demand G s t h + 3 ≤ G.degree h := by
  have choose (x : W) : ∃ y, (links G s).Reachable x y ∧
      (touches G s h x → G.Adj h y) := by
    by_cases hx : touches G s h x
    · obtain ⟨y,e,f⟩ := hx
      exact ⟨y,e,fun _ => f⟩
    exact ⟨x,.rfl,fun m => (hx m).elim⟩
  choose f hf using choose
  obtain ⟨r,_,b'⟩ := b.all_paths d five f fun x _ => (hf x).1
  have inj := Finset.card_image_iff.mp (b.same_size b').symm
  have sub : (t.filter (touches G s h)).image f ⊆ (t.image f).filter (G.Adj h) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨m,e⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem f m,(hf x).2 e⟩
  have a := Finset.card_le_card sub
  rw [Finset.card_image_of_injOn (fun _ m _ n eq =>
    inj (Finset.mem_filter.mp m).1 (Finset.mem_filter.mp n).1 eq)] at a
  have k := b'.sparse d (fun i mi => five i (b'.sub mi)) h
  unfold demand
  unfold holesAt at k
  omega

theorem Best.single_component (b : Best G s p t q) (d : Triple.Atlas R)
    (five : ∀ j ∈ s, G.degree j = 5) (hx : x ∈ t) (hy : y ∈ t)
    (path : (links G s).Reachable x y) : x = y := by
  have bx : Best G s p (insert x (t.erase x)) q := by rwa [Finset.insert_erase hx]
  have no := (bx.path (Finset.notMem_erase _ _) d five path).1
  exact Classical.byContradiction fun neq => no (Finset.mem_erase.mpr ⟨Ne.symm neq,hy⟩)

theorem Best.shared_low (b : Best G s p t q) (d : Triple.Atlas R)
    (five : ∀ j ∈ s, G.degree j = 5) (hx : x ∈ t) (hy : y ∈ t)
    (ax : touches G s h x) (ay : touches G s h y) (low : G.degree h ≤ 6) : x = y := by
  have bd : demand G s t h ≤ 1 := by have := b.across d five h; omega
  exact Finset.card_le_one.mp bd x (Finset.mem_filter.mpr ⟨hx,ax⟩)
    y (Finset.mem_filter.mpr ⟨hy,ay⟩)

theorem Best.reach_cover (b : Best G s p t q) (d : Triple.Atlas R)
    (five : ∀ j ∈ s, G.degree j = 5) (a : Finset W)
    (cover : ∀ i ∈ t, ∃ h ∈ a, touches G s h i) :
    t.card ≤ ∑ h ∈ a, capacity G h := by
  have sub : t ⊆ a.biUnion fun h => t.filter (touches G s h) := by
    intro i hi
    obtain ⟨h,m,v⟩ := cover i hi
    exact Finset.mem_biUnion.mpr ⟨h,m,Finset.mem_filter.mpr ⟨hi,v⟩⟩
  refine (Finset.card_le_card sub).trans (Finset.card_biUnion_le.trans
    (Finset.sum_le_sum fun h _ => ?_))
  change demand G s t h ≤ capacity G h
  have := b.across d five h
  unfold capacity
  omega

theorem restore_to (d : Triple.Atlas R) (five : ∀ j ∈ s, G.degree j = 5)
    (ok : Vertex.Proper (erase G (· ∈ s)) p) (a : Finset W)
    (cover : ∀ i ∈ s, ∃ y ∈ a, (links G s).Reachable i y) :
    ∃ t q, t ⊆ a ∧ Best G s p t q := by
  have h (x : W) : ∃ y, x ∈ s → y ∈ a ∧ (links G s).Reachable x y := by
    by_cases m : x ∈ s
    · obtain ⟨y,j,e⟩ := cover x m
      exact ⟨y,fun _ => ⟨j,e⟩⟩
    exact ⟨x,fun v => (m v).elim⟩
  choose f hf using h
  obtain ⟨t,q,b⟩ := best ok
  obtain ⟨r,_,c⟩ := b.all_paths d five f fun i mi => (hf i (b.sub mi)).2
  exact ⟨_,r,Finset.image_subset_iff.mpr (fun i m => (hf i (b.sub m)).1),c⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Pentads
