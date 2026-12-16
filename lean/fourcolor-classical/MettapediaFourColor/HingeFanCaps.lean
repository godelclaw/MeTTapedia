import MettapediaFourColor.HingeFanDisk
import MettapediaFourColor.FiveRingCapped

/-!
# Rejoining two spherical children across a pentagonal annulus

A separate palette acts on each whole disk. The last seam is read
backwards in the disk and forwards in the cylinder coordinates.
The total size of the children drops, including both fan fillings.
-/
namespace FourColor.FiveRingReturn.FanCaps
open SimpleGraph Mettapedia.GraphTheory.FourColor
open IndexedTriangularDisk CylinderDarts FiveCylinder FiveBandPalette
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
  (plain : ∀ s, NativeSimpleCore.Simple (R s))

def anchor (s : Bool) : Column := if s then 4 else 0
abbrev child (s : Bool) := FanDisk.map (caps s) (plain s) (anchor s)
abbrev Field (s : Bool) := (rotationPrimalGraph (child R caps plain s)).Coloring Colour
abbrev old (s : Bool) := FanDisk.old (caps s) (plain s) (anchor s)

abbrev size (s : Bool) := Nat.card (child R caps plain s).D
abbrev spherical (s : Bool) := EulerianSphere.Geometry (child R caps plain s)

theorem geometry (s : Bool) : EulerianSphere.Geometry (child R caps plain s) :=
  FanDisk.spherical (caps s) (plain s) (anchor s)

theorem cost (s : Bool) : Nat.card (child R caps plain s).D =
    Nat.card (Inner (R s)) + 9 := by
  have split := inner_outer_count (R s)
  rw [outer_dart_count,(caps s).outer_count] at split
  simp only [Column,Fintype.card_eq_nat_card,Nat.card_fin] at split
  rw [FanDisk.darts]
  omega

theorem total (n : ℕ) :
    Nat.card (child R caps plain false).D + Nat.card (child R caps plain true).D +
      (30*n + 12) = Nat.card (CappedBand.Dart (I := Column) R n) := by
  have count := CappedBand.dart_count (I := Column) R n
  simp only [Column,Fintype.card_eq_nat_card,Nat.card_fin] at count
  rw [cost,cost,count]
  ring

def pull (s : Bool) (C : Field R caps plain s) : (rotationPrimalGraph (R s)).Coloring Colour :=
  .mk (fun v => C (old R caps plain s v))
    (fun e => C.valid (FanDisk.preserved (caps s) (plain s) (anchor s) e))

theorem prescribed (s : Bool) (C : Field R caps plain s) :
    Fan.rooted (pull R caps plain s C ∘ (caps s).port) (anchor s) := by
  refine ⟨?_,fun i h => C.valid (FanDisk.root_adjacent (caps s) (plain s) _ i h)⟩
  intro i
  apply (pull R caps plain s C).valid
  rw [← cycle_apply]
  cases s
  · exact FanDisk.adjacent (caps false) i
  · have edge := FanDisk.adjacent (caps true) (cycle i)
    simp only [capStep,ite_true,Equiv.symm_apply_apply] at edge
    exact edge.symm

theorem join {n : ℕ} (size : 0 < n) (C : ∀ s, Field R caps plain s) :
    ∃ (D : (primal cycle R caps 0 no_fixed n).Coloring Colour) (p : Bool → Fan.Palette),
      ∀ s v, D (.inl ⟨s,v⟩) = p s (C s (old R caps plain s v)) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero size.ne'
  obtain ⟨l,r,path⟩ := Fan.bridge (prescribed R caps plain false (C false))
    (prescribed R caps plain true (C true)) k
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

/-- Full spherical induction allows a child to have new vertex degrees. -/
def Below (limit : ℕ) : Prop :=
  ∀ {W F : Type} [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F]
    (S : RotationSystem.{0, 0, 0} W F), EulerianSphere.Geometry S →
    Nat.card S.D < limit → (rotationPrimalGraph S).Colorable 4

theorem supply {V E : Bool → Type}
    [∀ s, Fintype (V s)] [∀ s, DecidableEq (V s)]
    [∀ s, Fintype (E s)] [∀ s, DecidableEq (E s)]
    (R : ∀ s, RotationSystem.{0, 0, 0} (V s) (E s))
    (caps : ∀ s, Cap (R s) (capStep cycle s))
    (plain : ∀ s, NativeSimpleCore.Simple (R s))
    {limit : ℕ} (less : ∀ s, size R caps plain s < limit) (ih : Below limit) :
    Nonempty (∀ s, Field R caps plain s) := by
  have ok (s : Bool) : Nonempty (Field R caps plain s) :=
    ih (child R caps plain s) (geometry R caps plain s) (less s)
  exact ⟨fun s => Classical.choice (ok s)⟩

end
end FourColor.FiveRingReturn.FanCaps
