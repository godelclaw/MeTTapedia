import MettapediaFourColor.HingeSixDisk
import MettapediaFourColor.HingeFanCaps

/-!
# Rejoining two spherical children across a hexagonal annulus

The two alternating triangles on the independently closed shores give
the palette frames. All vertices on each shore use its one permutation.
-/
namespace FourColor.SixRing.Caps
open SimpleGraph Mettapedia.GraphTheory.FourColor
open IndexedTriangularDisk CylinderDarts FiveRingReturn
open CappedBand GoertzelV24FaceDualConnectedness TriangularDiskDouble

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {V E : Bool → Type*}
  [∀ s, Fintype (V s)] [∀ s, DecidableEq (V s)]
  [∀ s, Fintype (E s)] [∀ s, DecidableEq (E s)]
  (R : ∀ s, RotationSystem (V s) (E s))
  (caps : ∀ s, Cap (R s) (capStep cycle s))

/-- The two complete cap colourings and one path of compatible rows
determine a colouring on the actual rotation. -/
theorem assembleCaps {n : ℕ} (C : (s : Bool) → (rotationPrimalGraph (R s)).Coloring Colour)
    (path : Run (n + 1) (C false ∘ (caps false).port) (C true ∘ (caps true).port)) :
    ∃ D : (primal cycle R caps 0 no_fixed n).Coloring Colour,
      ∀ s v, D (.inl ⟨s,v⟩) = C s v := by
  obtain ⟨f,l,r,around,bands⟩ := row_chain path
  refine assembleRows cycle R caps 0 no_fixed C f l r ?_ ?_
  · intro j i
    rw [cycle_apply]
    exact around j i
  · intro i j
    rw [cycle_apply]
    exact (bands i).2.2 j

variable (plain : ∀ s, NativeSimpleCore.Simple (R s))

abbrev child (s : Bool) := Disk.child (caps s) (plain s)
abbrev Field (s : Bool) := (rotationPrimalGraph (child R caps plain s)).Coloring Colour
abbrev old (s : Bool) := Disk.old (caps s) (plain s)

abbrev size (s : Bool) := Nat.card (child R caps plain s).D
abbrev spherical (s : Bool) := EulerianSphere.Geometry (child R caps plain s)

theorem geometry (s : Bool) : EulerianSphere.Geometry (child R caps plain s) :=
  Disk.spherical (caps s) (plain s)

theorem cost (s : Bool) : Nat.card (child R caps plain s).D =
    Nat.card (Inner (R s)) + 12 := by
  have split := inner_outer_count (R s)
  rw [outer_dart_count,(caps s).outer_count] at split
  simp only [Column,Fintype.card_eq_nat_card,Nat.card_fin] at split
  rw [Disk.darts]
  omega

theorem total (n : ℕ) :
    Nat.card (child R caps plain false).D + Nat.card (child R caps plain true).D +
      (36*n + 12) = Nat.card (CappedBand.Dart (I := Column) R n) := by
  have count := CappedBand.dart_count (I := Column) R n
  simp only [Column,Fintype.card_eq_nat_card,Nat.card_fin] at count
  rw [cost,cost,count]
  ring

def pull (s : Bool) (C : Field R caps plain s) : (rotationPrimalGraph (R s)).Coloring Colour :=
  .mk (fun v => C (old R caps plain s v))
    (fun e => C.valid (Disk.preserved (caps s) (plain s) e))

/-- Read the old vertex in a child before normalizing the palette. -/
def readColour (s : Bool) (C : Field R caps plain s) (v : V s) : Colour :=
  C (old R caps plain s v)

variable (alt : ∀ s, Disk.Alternates (caps s))

include alt in
theorem prescribed (s : Bool) (C : Field R caps plain s) :
    triangle (pull R caps plain s C ∘ (caps s).port) := by
  refine ⟨?_,
    C.valid (Disk.link (caps s) (plain s) (alt s) 0 2 (by decide) (by decide) (by decide)),
    C.valid (Disk.link (caps s) (plain s) (alt s) 0 4 (by decide) (by decide) (by decide)),
    C.valid (Disk.link (caps s) (plain s) (alt s) 2 4 (by decide) (by decide) (by decide))⟩
  intro i
  apply (pull R caps plain s C).valid
  rw [← cycle_apply]
  cases s
  · exact Disk.adjacent (caps false) i
  · have edge := Disk.adjacent (caps true) (cycle i)
    simp only [capStep,ite_true,Equiv.symm_apply_apply] at edge
    exact edge.symm

include alt in
theorem join {n : ℕ} (size : 0 < n) (C : ∀ s, Field R caps plain s) :
    ∃ (D : (primal cycle R caps 0 no_fixed n).Coloring Colour) (p : Bool → Fan.Palette),
      ∀ s v, D (.inl ⟨s,v⟩) = p s (readColour R caps plain s (C s) v) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero size.ne'
  obtain ⟨l,r,path⟩ := bridge (prescribed R caps plain alt false (C false))
    (prescribed R caps plain alt true (C true)) k
  let p : Bool → Fan.Palette := fun s => if s then r else l
  let f (s : Bool) := pull R caps plain s (C s)
  let d (s : Bool) : (rotationPrimalGraph (R s)).Coloring Colour :=
    .mk (fun v => p s (f s v)) (fun e => (p s).injective.ne ((f s).valid e))
  obtain ⟨D,same⟩ := assembleCaps R caps d (n := k+1) path
  exact ⟨D,p,same⟩

end
section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

theorem supply {V E : Bool → Type}
    [∀ s, Fintype (V s)] [∀ s, DecidableEq (V s)]
    [∀ s, Fintype (E s)] [∀ s, DecidableEq (E s)]
    (R : ∀ s, RotationSystem.{0, 0, 0} (V s) (E s))
    (caps : ∀ s, Cap (R s) (capStep cycle s))
    (plain : ∀ s, NativeSimpleCore.Simple (R s))
    {limit : ℕ} (less : ∀ s, size R caps plain s < limit)
    (ih : FiveRingReturn.FanCaps.Below limit) :
    Nonempty (∀ s, Field R caps plain s) := by
  have ok (s : Bool) : Nonempty (Field R caps plain s) :=
    ih (child R caps plain s) (geometry R caps plain s) (less s)
  exact ⟨fun s => Classical.choice (ok s)⟩

end
end FourColor.SixRing.Caps
