import MettapediaFourColor.LocalPortFringeStep
import MettapediaFourColor.LocalPortFourSites

/-!
# Restoring four consecutive surviving neighbours

The only exchange is carried out in the current exterior. The separation
on a punctured disk persists after more vertices have been erased.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Pentads.Curvature.Fringe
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

attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

open FourColor.Augment.Local.Port.Height.Flood (Fives)

variable [Fintype W] [G.LocallyFinite] [DecidableEq W] (geo : WheelGeometricDomain.Data R)

def Windows (R : Data G) :=
  ∀ ⦃x⦄ {k} [NeZero k] {r : Fin k → W}, 5 ≤ k →
    RimAt R x r → Divides (erase G (· = x)) r

theorem four_test {k : ℕ} [NeZero k] (h : 4 ≤ k) :
    CrossTest (Fin.castLE h) := by
  constructor
  · apply Fin.ext
    rw [Fin.val_add,Fin.val_one']
    simp [Nat.mod_eq_of_lt (by omega : 1 < k)]
  intro j ne b c
  simp only [FourColor.Augment.Local.Port.Dual.between,Fin.lt_def,Fin.le_def,Fin.val_castLE] at b c
  rw [ne_eq,Fin.ext_iff] at ne
  simp only [Fin.val_castLE] at ne
  change j.val ≠ 0 at ne
  norm_num at b c
  omega

variable (disks : Windows R)
include disks geo

theorem restore (m : x ∈ edge G s) (v : 0 ≤ weight G sᶜ x)
    (ok : Vertex.Proper (erase G (· ∈ Insert.insert x s)) p) :
    ∃ r, Vertex.Route (erase G (· ∈ Insert.insert x s)) p r ∧
      Vertex.Proper (erase G (· ∈ s)) r := by
  suffices claim : ∃ q, Vertex.Route (erase G (· ∈ Insert.insert x s)) p q ∧
      ∃ c, ∀ ⦃i⦄, i ∉ s → G.Adj x i → q i ≠ c by
    obtain ⟨q,a,c,free⟩ := claim
    have d := fill_free (x := x) (Vertex.route_proper ok a) c (fun j n e =>
      free (fun mi => n (Finset.mem_insert.mpr (.inr mi))) e)
    rw [Finset.erase_insert (mem.mp m).1] at d
    exact ⟨_,a.trans (isolated (Finset.mem_insert_self _ _) q c),d⟩
  rcases classify geo m v with small|⟨size,row⟩
  · have spare : ¬(Finset.univ : Finset Ink) ⊆ (spokesIn G sᶜ x).image p := by
      intro sub
      have := (Finset.card_le_card sub).trans Finset.card_image_le
      have k : (Finset.univ : Finset Ink).card = 4 := by decide
      omega
    obtain ⟨a,_,f⟩ := Finset.not_subset.mp spare
    exact ⟨p,.refl,a,fun i out link => fun e =>
      f (Finset.mem_image.mpr ⟨i,mem_spokesIn.mpr ⟨Finset.mem_compl.mpr out,link⟩,e⟩)⟩
  have five := geo.minimum_degree x
  have : NeZero (G.degree x) := ⟨by omega⟩
  obtain ⟨z,o,run⟩ := first_strip geo rfl (Finset.card_pos.mp (by omega :
      0 < (spokesIn G sᶜ x).card)) row
  let l := Fin.castLE (show 4 ≤ G.degree x by omega)
  have cut : Divides (erase G (· ∈ Insert.insert x s)) z := by
    intro w a i turn
    obtain ⟨j,n,u,b,f,k⟩ := disks five o w a i turn
    refine ⟨j,n,u,b,?_,k⟩
    intro r t e same
    exact f ⟨fun h => e.1 (Finset.mem_insert.mpr (.inl h)),
      fun h => e.2.1 (Finset.mem_insert.mpr (.inl h)),e.2.2⟩ same
  obtain ⟨w,path,c,gone⟩ := release cut l (four_test _) p
  have set : Finset.univ.image (z ∘ l) = spokesIn G sᶜ x := by
    apply Finset.eq_of_subset_of_card_le
    · intro i hi
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
      exact mem_spokesIn.mpr ⟨run (l j) (by rw [size]; exact j.isLt),o.spoke _⟩
    rw [Finset.card_image_of_injective _ (o.dist.comp (Fin.castLE_injective _))]
    simp [size]
  refine ⟨w,?_,c,?_⟩
  · rcases path with rfl|e
    · exact .refl
    exact .single e
  intro i out e
  have a : i ∈ spokesIn G sᶜ x := mem_spokesIn.mpr ⟨Finset.mem_compl.mpr out,e⟩
  rw [← set] at a
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp a
  exact gone j

end
end FourColor.Augment.Local.Port.Dual.Moment.Pentads.Curvature.Fringe
