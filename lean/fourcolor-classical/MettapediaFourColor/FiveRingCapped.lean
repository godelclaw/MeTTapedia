import MettapediaFourColor.HingeReturn
import MettapediaFourColor.CappedBandCapEdges

/-!
# One band suffices as a smaller spherical target

Keep both indexed disks, including the registration of every port.
Any colouring of the one-band target gives compatible boundary words.
Return to the first rim before crossing the original band.
-/
namespace FourColor.FiveRingReturn
open SimpleGraph Mettapedia.GraphTheory.FourColor
open IndexedTriangularDisk CylinderDarts FiveCylinder FiveBandPalette
open CappedBand GoertzelV24FaceDualConnectedness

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

private def faces {n : ℕ} (C : (s : Bool) → (rotationPrimalGraph (R s)).Coloring Colour)
    (f : Row n → Word) : Vertex n V Column → Colour
  | .inl ⟨s,v⟩ => C s v
  | .inr (r,i) => f r.succ.castSucc i

private theorem agrees {n : ℕ} (C : (s : Bool) → (rotationPrimalGraph (R s)).Coloring Colour)
    {f : Row n → Word}
    (l : f 0 = fun i => C false ((caps false).port i))
    (r : f (Fin.last (n + 1)) = fun i => C true ((caps true).port i))
    (j : Row n) (i : Column) :
    faces R C f (rowVertex cycle R caps n j i) = f j i := by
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

/-- The two complete cap colourings and one path of compatible rows
determine a colouring on the actual rotation. -/
theorem assembleCaps {n : ℕ} (C : (s : Bool) → (rotationPrimalGraph (R s)).Coloring Colour)
    (path : Run (n + 1) (C false ∘ (caps false).port) (C true ∘ (caps true).port)) :
    ∃ D : (primal cycle R caps 0 no_fixed n).Coloring Colour,
      ∀ s v, D (.inl ⟨s,v⟩) = C s v := by
  obtain ⟨f,l,r,around,bands⟩ := row_chain.mp path
  have ok := agrees R caps C l r
  refine ⟨.mk (faces R C f) ?_,fun _ _ => rfl⟩
  rintro x y ⟨d,rfl,rfl⟩
  change faces R C f (source cycle R caps n d) ≠
    faces R C f (source cycle R caps n (flip cycle R caps n d))
  rw [CappedBand.reverse_source_target]
  rcases d with ⟨s,d⟩ | d
  · change C s ((R s).vertOf d.val) ≠ C s ((R s).vertOf (TriangularDiskDouble.innerPhi (R s) d).val)
    rw [TriangularDiskDouble.phi_val,TriangularDiskDouble.source_phi]
    exact (C s).valid ⟨d.val,rfl,rfl⟩
  · change faces R C f (source cycle R caps n (.inr d)) ≠
      faces R C f (source cycle R caps n (.inr ((d.1.1,d.1.2+1),d.2)))
    rw [CappedBand.source_band,CappedBand.source_band,ok,ok]
    rcases (band_point_adj cycle no_fixed n d).2 with edge|edge
    · exact obey around bands edge
    · exact (obey around bands edge).symm

theorem inflate {n : ℕ} (size : 4 ≤ n)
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
  have path := Loop.from_one size ab
  let cut (s : Bool) : (rotationPrimalGraph (R s)).Coloring Colour :=
    .mk (fun v => C (.inl ⟨s,v⟩))
      (fun e => C.valid (cap_adjacent cycle R caps 0 no_fixed 0 s _ _ e))
  obtain ⟨D,same⟩ := assembleCaps R caps cut path
  exact ⟨D,fun v => same v.1 v.2⟩
end
end FourColor.FiveRingReturn
