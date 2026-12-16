import MettapediaFourColor.CappedBandCapEdges

/-!
# Assembling two whole disks with a shared array of rows

The interface index, its rotation and the palette are arbitrary.
Both endpoint equalities and every adjacency constrain the same array.
-/
namespace FourColor.CappedBand
open SimpleGraph Mettapedia.GraphTheory.FourColor
open IndexedTriangularDisk CylinderDarts GoertzelV24FaceDualConnectedness

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {α I : Type*} [Fintype I] [DecidableEq I] {V E : Bool → Type*}
  [∀ s, Fintype (V s)] [∀ s, DecidableEq (V s)]
  [∀ s, Fintype (E s)] [∀ s, DecidableEq (E s)]
  (cycle : Equiv.Perm I) (R : ∀ s, RotationSystem (V s) (E s))
  (caps : ∀ s, Cap (R s) (capStep cycle s))

private def faces {n : ℕ} (C : (s : Bool) → (rotationPrimalGraph (R s)).Coloring α)
    (f : Row n → I → α) : Vertex n V I → α
  | .inl ⟨s,v⟩ => C s v
  | .inr (r,i) => f r.succ.castSucc i

omit [Fintype I] [DecidableEq I] in
private theorem agrees {n : ℕ} (C : (s : Bool) → (rotationPrimalGraph (R s)).Coloring α)
    {f : Row n → I → α}
    (l : f 0 = fun i => C false ((caps false).port i))
    (r : f (Fin.last (n + 1)) = fun i => C true ((caps true).port i))
    (j : Row n) (i : I) :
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

omit [Fintype I] [DecidableEq I] in
private theorem obey {n : ℕ} {f : Row n → I → α}
    (rings : ∀ j, ∀ i, f j i ≠ f j (cycle i))
    (bands : ∀ i : Fin (n + 1), ∀ j, f i.succ j ≠ f i.castSucc j ∧
      f i.succ j ≠ f i.castSucc (cycle j))
    {v w : CyclicBandFold.Vertex n I} (h : CyclicBandFold.rel cycle n v w) :
    f v.1 v.2 ≠ f w.1 w.2 := by
  rcases v with ⟨r,i⟩
  rcases w with ⟨s,j⟩
  rcases h with ⟨rfl,rfl⟩ | ⟨adj,cols⟩
  · change f r i ≠ f r (cycle i)
    exact rings r i
  · change r.val + 1 = s.val at adj
    let d : Fin (n + 1) := ⟨r.val,by omega⟩
    have rr : d.castSucc = r := Fin.ext rfl
    have ss : d.succ = s := Fin.ext adj
    have cross := bands d j
    rw [rr,ss] at cross
    change f r i ≠ f s j
    rcases cols with e|e
    · change j = i at e
      rw [← e]; exact cross.1.symm
    · change i = cycle j at e
      rw [e]; exact cross.2.symm

/-- The two complete cap colourings and one path of compatible rows
determine a colouring on the actual rotation. -/
theorem assembleRows (root : I) (no_fixed : ∀ i, cycle i ≠ i) {n : ℕ}
    (C : (s : Bool) → (rotationPrimalGraph (R s)).Coloring α)
    (f : Row n → I → α)
    (l : f 0 = fun i => C false ((caps false).port i))
    (r : f (Fin.last (n + 1)) = fun i => C true ((caps true).port i))
    (around : ∀ j i, f j i ≠ f j (cycle i))
    (bands : ∀ i : Fin (n + 1), ∀ j, f i.succ j ≠ f i.castSucc j ∧
      f i.succ j ≠ f i.castSucc (cycle j)) :
    ∃ D : (primal cycle R caps root no_fixed n).Coloring α,
      ∀ s v, D (.inl ⟨s,v⟩) = C s v := by
  have ok := agrees cycle R caps C l r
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
    · exact obey cycle around bands edge
    · exact (obey cycle around bands edge).symm

end
end FourColor.CappedBand
