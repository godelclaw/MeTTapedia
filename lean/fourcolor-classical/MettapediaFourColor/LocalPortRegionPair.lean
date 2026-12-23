import MettapediaFourColor.LocalPortRegionPatch

/-!
# Colouring two touching patches from one smaller input

The two patches are disjoint as sets of vertices. Their connecting
edges are allowed and force distinct colours. Every edge outside each
individual patch retains the constraint on its two endpoints.
-/
namespace FourColor.Augment.Local.Port.Region
open Equiv Equiv.Perm SimpleGraph
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalOverlap QuotientDartGeometry SingleClusterQuotient
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

open PhysicalKempeBoundary
variable {V : Type} {G : SimpleGraph V} {x y : V} {A B : Set V}

def Supply (G : SimpleGraph V) :=
  ∀ {W : Type} [Finite W] (q : V → W), Disks G q → ∀ d : G.Dart, q d.fst = q d.snd →
    Nonempty ((G.map q).Coloring Color)

def part (A B : Set V) (v : V) := if v ∈ A then A else if v ∈ B then B else {v}

theorem first (h : x ∈ A) : part A B x = A := ite_eq_left h
theorem second (sep : Disjoint A B) (h : x ∈ B) : part A B x = B := by
  rw [part,ite_eq_right (fun k => Set.disjoint_left.mp sep k h),ite_eq_left h]

theorem member (A B : Set V) (v : V) : v ∈ part A B v := by
  unfold part
  split
  · assumption
  split
  · assumption
  rfl

theorem same (sep : Disjoint A B) (v w : V) : part A B v = part A B w ↔ v ∈ part A B w := by
  refine ⟨fun e => e ▸ member A B v,?_⟩
  by_cases a : w ∈ A
  · rw [first a]
    exact first
  by_cases b : w ∈ B
  · rw [second sep b]
    exact second sep
  have rest : part A B w = {w} := by rw [part,ite_eq_right a,ite_eq_right b]
  rw [rest]
  exact fun h => (congrArg (part A B) (show v = w from h)).trans rest

structure Joint (G : SimpleGraph V) (A B : Set V) (p : V → Ink) : Prop where
  left : ∀ u ∈ A, ∀ v ∈ A, p u = p v
  right : ∀ u ∈ B, ∀ v ∈ B, p u = p v
  edge : ∀ ⦃u v⦄, G.Adj u v → (u ∈ A → v ∉ A) → (u ∈ B → v ∉ B) → p u ≠ p v

variable [Finite V] [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) (con : G.Connected)

include geo con in
theorem pair (a : Patch G x A) (b : Patch G y B) (sep : Disjoint A B)
    (e : G.Dart) (hl : e.fst ∈ A) (hr : e.snd ∈ A) (small : Supply G) :
    ∃ p, Joint G A B p := by
  let q := Set.rangeFactorization (part A B)
  have region (c : Set.range (part A B)) : ∃ t, Patch G t (RegionOf q c) := by
    obtain ⟨_,v,rfl⟩ := c
    have eq : RegionOf q (q v) = part A B v := by
      ext w
      exact Subtype.ext_iff.trans (same sep w v)
    change ∃ t, Patch G t (RegionOf q (q v))
    rw [eq,part]
    split
    · exact ⟨x,a⟩
    split
    · exact ⟨y,b⟩
    exact ⟨v,singleton v⟩
  have disks : Disks G q := by
    constructor
    · intro c
      obtain ⟨t,h⟩ := region c
      exact h.connected
    intro c
    obtain ⟨t,h⟩ := region c
    exact h.complement geo con
  have ca (u) (mu : u ∈ A) (v) (mv : v ∈ A) : q u = q v :=
    Subtype.ext ((first mu).trans (first mv).symm)
  obtain ⟨C⟩ := small q disks e (ca _ hl _ hr)
  let p := fun u => palette (C (q u))
  refine ⟨p,fun u hu v hv => congrArg (palette ∘ C) (ca u hu v hv),?_,?_⟩
  · intro u hu v hv
    have eq : q u = q v := Subtype.ext ((second sep hu).trans (second sep hv).symm)
    exact congrArg (palette ∘ C) eq
  intro u v link left right
  have ne : q u ≠ q v := by
    intro eq
    have mem := (same sep u v).mp (congrArg Subtype.val eq)
    unfold part at mem
    split at mem
    next t => exact left mem t
    split at mem
    next t => exact right mem t
    exact link.ne mem
  exact palette.injective.ne (C.valid (map_adj_apply' link ne))

end
end FourColor.Augment.Local.Port.Region
