import MettapediaFourColor.FiveRingThreshold
import MettapediaFourColor.CappedBandEdges

/-!
# One band suffices as a smaller spherical target

Keep both indexed disks, including the registration of every port.
Any colouring of the one-band target gives compatible boundary words.
Use the seven-band theorem to insert all missing rows at once.
-/
namespace FourColor.FiveRingReturn
open SimpleGraph Mettapedia.GraphTheory.FourColor
open IndexedTriangularDisk CylinderDarts FiveCylinder FiveBandPalette
open CappedBand

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {V E : Bool → Type*}
  [∀ s, Fintype (V s)] [∀ s, DecidableEq (V s)]
  [∀ s, Fintype (E s)] [∀ s, DecidableEq (E s)]
  (R : ∀ s, RotationSystem (V s) (E s))
  (caps : ∀ s, Cap (R s) (capStep cycle s))

private def faces {n : ℕ} (C : (primal cycle R caps 0 no_fixed 0).Coloring Colour)
    (f : Row n → Word) : Vertex n V Column → Colour
  | .inl v => C (.inl v)
  | .inr (r,i) => f r.succ.castSucc i

private theorem agrees {n : ℕ} (C : (primal cycle R caps 0 no_fixed 0).Coloring Colour)
    {f : Row n → Word}
    (l : f 0 = fun i => C (rowVertex cycle R caps 0 0 i))
    (r : f (Fin.last (n + 1)) = fun i => C (rowVertex cycle R caps 0 (Fin.last 1) i))
    (j : Row n) (i : Column) :
    faces R caps C f (rowVertex cycle R caps n j i) = f j i := by
  unfold rowVertex
  split
  · have eq : j = 0 := Fin.ext (by assumption)
    rw [eq,l]; rfl
  · split
    · have eq : j = Fin.last (n + 1) := Fin.ext (by assumption)
      rw [eq,r]; rfl
    · simp only [faces]
      congr 2
      apply Fin.ext
      simp only [Fin.val_castSucc,Fin.val_succ]
      omega

private theorem obey {n : ℕ} {f : Row n → Word}
    (rings : ∀ j, rim (f j)) (bands : ∀ i : Fin (n + 1), joins (f i.castSucc) (f i.succ))
    {v w : CyclicBandFold.Vertex n Column} (h : CyclicBandFold.rel cycle n v w) :
    f v.1 v.2 ≠ f w.1 w.2 := by
  rcases v with ⟨r,i⟩
  rcases w with ⟨s,j⟩
  rcases h with ⟨rfl,rfl⟩ | ⟨adj,cols⟩
  · change f r i ≠ f r (cycle i)
    rw [cycle_apply]; exact rings r i
  · change r.val + 1 = s.val at adj
    let d : Fin (n + 1) := ⟨r.val,by omega⟩
    have rr : d.castSucc = r := Fin.ext rfl
    have ss : d.succ = s := Fin.ext adj
    have cross := (bands d).2.2 j
    rw [rr,ss] at cross
    change f r i ≠ f s j
    rcases cols with e|e
    · change j = i at e
      rw [← e]; exact cross.1.symm
    · change i = cycle j at e
      rw [e,cycle_apply]; exact cross.2.symm

theorem inflate {n : ℕ} (size : 6 ≤ n)
    (C : (primal cycle R caps 0 no_fixed 0).Coloring Colour) :
    ∃ D : (primal cycle R caps 0 no_fixed n).Coloring Colour,
      ∀ v, D (.inl v) = C (.inl v) := by
  let a (r : Row 0) : Word := fun i => C (rowVertex cycle R caps 0 r i)
  have rings (r : Row 0) : rim (a r) := by
    intro i
    unfold a
    rw [← cycle_apply]
    exact C.valid (horizontal cycle R caps 0 no_fixed 0 r i)
  have ab : joins (a 0) (a (Fin.last 1)) := by
    refine ⟨rings _,rings _,fun i => ⟨?_,?_⟩⟩
    · exact (C.valid (vertical cycle R caps 0 no_fixed 0 0 i)).symm
    · rw [← cycle_apply]
      exact (C.valid (diagonal cycle R caps 0 no_fixed 0 0 i)).symm
  obtain ⟨k,first,_⟩ := unique_key ab.1
  have path : Run (n + 1) (a 0) (a (Fin.last 1)) :=
    transport (by omega) ab.1 ab.2.1 first (conserved ab first)
  obtain ⟨f,l,r,around,bands⟩ := row_chain.mp path
  have ok := agrees R caps C l r
  refine ⟨.mk (faces R caps C f) ?_,fun _ => rfl⟩
  rintro x y ⟨d,rfl,rfl⟩
  change faces R caps C f (source cycle R caps n d) ≠
    faces R caps C f (source cycle R caps n (flip cycle R caps n d))
  rw [CappedBand.reverse_source_target]
  rcases d with ⟨s,d⟩ | d
  · exact C.valid (face_adj cycle R caps 0 no_fixed 0 (.inl ⟨s,d⟩))
  · change faces R caps C f (source cycle R caps n (.inr d)) ≠
      faces R caps C f (source cycle R caps n (.inr ((d.1.1,d.1.2+1),d.2)))
    rw [CappedBand.source_band,CappedBand.source_band,ok,ok]
    rcases (band_point_adj cycle no_fixed n d).2 with edge|edge
    · exact obey around bands edge
    · exact (obey around bands edge).symm
end
end FourColor.FiveRingReturn
