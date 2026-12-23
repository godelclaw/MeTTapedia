import MettapediaFourColor.LocalPortRegionPair

/-!
# One colouring for a family of touching regions

Finish a family of disjoint connected regions with singleton fibres
for uncovered vertices. Each region needs a connected complement.
Edges between regions impose inequalities on the very same colouring.
-/
namespace FourColor.Augment.Local.Port.Region
open Equiv Equiv.Perm SimpleGraph
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalOverlap QuotientDartGeometry SingleClusterQuotient
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
open Wheel PhysicalKempeBoundary

variable {V J : Type} {G : SimpleGraph V} (K : J → Set V)

def group (x : V) := {y | y = x ∨ ∃ j, x ∈ K j ∧ y ∈ K j}

structure Regions (G : SimpleGraph V) (K : J → Set V) : Prop where
  unique : ∀ ⦃i j x⦄, x ∈ K i → x ∈ K j → i = j
  inside : ∀ i, (G.induce (K i)).Connected
  outside : ∀ i, (G.induce (K i)ᶜ).Connected

structure Paints (G : SimpleGraph V) (K : J → Set V) (p : V → Ink) : Prop where
  same : ∀ j, ∀ x ∈ K j, ∀ y ∈ K j, p x = p y
  diff : ∀ ⦃x y⦄, G.Adj x y → (∀ j, x ∈ K j → y ∉ K j) → p x ≠ p y

variable {K} (a : Regions G K)

include a in
theorem class_of {j : J} {x : V} (h : x ∈ K j) : group K x = K j := by
  ext y
  constructor
  · rintro (rfl|⟨i,u,v⟩)
    · exact h
    exact (a.unique u h) ▸ v
  exact fun v => .inr ⟨j,h,v⟩

include a in
theorem equivalent (x y : V) : group K x = group K y ↔ x ∈ group K y := by
  refine ⟨fun h => h ▸ (show x ∈ group K x from .inl rfl),?_⟩
  rintro (rfl|⟨j,h,k⟩)
  · rfl
  exact (class_of a k).trans (class_of a h).symm

variable [Finite V] [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) (con : G.Connected)

include a geo con in
theorem family (e : G.Dart) {i : J} (hl : e.fst ∈ K i) (hr : e.snd ∈ K i)
    (small : Supply G) : ∃ p, Paints G K p := by
  let q := Set.rangeFactorization (group K)
  have both (c : Set.range (group K)) :
      (G.induce (RegionOf q c)).Connected ∧ (G.induce (RegionOf q c)ᶜ).Connected := by
    obtain ⟨_,v,rfl⟩ := c
    have eq : RegionOf q (q v) = group K v := by
      ext w
      exact Subtype.ext_iff.trans (equivalent a w v)
    change (G.induce (RegionOf q (q v))).Connected ∧ (G.induce (RegionOf q (q v))ᶜ).Connected
    rw [eq]
    by_cases h : ∃ j, v ∈ K j
    · obtain ⟨j,h⟩ := h
      rw [class_of a h]
      exact ⟨a.inside j,a.outside j⟩
    have single : group K v = {v} := by
      ext w
      exact or_iff_left (fun ⟨j,hv,_⟩ => h ⟨j,hv⟩)
    rw [single]
    exact ⟨(singleton v).connected,(singleton v).complement geo con⟩
  have disks : Disks G q := ⟨fun c => (both c).1,fun c => (both c).2⟩
  have same (j : J) (x) (hx : x ∈ K j) (y) (hy : y ∈ K j) : q x = q y :=
    Subtype.ext ((class_of a hx).trans (class_of a hy).symm)
  obtain ⟨C⟩ := small q disks e (same i _ hl _ hr)
  refine ⟨fun x => palette (C (q x)),fun j x u y v => congrArg (palette ∘ C) (same j x u y v),?_⟩
  intro x y adj off
  have ne : q x ≠ q y := by
    intro eq
    obtain ⟨j,v,u⟩ := ((equivalent a x y).mp (congrArg Subtype.val eq)).resolve_left adj.ne
    exact off j u v
  exact palette.injective.ne (C.valid (map_adj_apply' adj ne))

end
end FourColor.Augment.Local.Port.Region
