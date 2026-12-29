import MettapediaFourColor.LocalPortFringeCycle

/-!
# A pentagonal cut has a singleton shore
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

variable {b : Finset W} {v z : W}
include geo

/-- Two differently coloured regions entering a separating vertex
must leave room on its link for both ends of a run. -/
theorem room (e : G.Adj x y) (m : y ∉ s)
    (clear : ∀ i, G.Adj y i → i ∉ s) : 3 ≤ (spokesIn G sᶜ x).card := by
  obtain ⟨a,ha⟩ := prev geo e
  obtain ⟨b,hb⟩ := prev geo e.symm
  have ht := Corner.rotate R geo.triangular hb
  have ya := (Corner.rotate R geo.triangular ha).1
  have yb := hb.2.1
  have ab : a ≠ b := fun eq => one_way geo ha (eq.symm ▸ ht)
  have incl : ({y,a,b} : Finset W) ⊆ spokesIn G sᶜ x := by
    simp [Finset.insert_subset_iff,m,e,clear _ ya,clear _ yb,ha.2.1,ht.1]
  have size := Finset.card_le_card incl
  simpa [ya.ne,yb.ne,ab] using size

omit [Fintype W] [DecidableEq W] in
/-- A run leaving a region must point to the corner immediately before
the singleton. There is only one such corner. -/
theorem turn_to [Finite W] (star : ∀ i, G.Adj v i ↔ i ∈ b)
    (mz : z ∈ b) (out : v ∉ s) (a : (spokesIn G s z).Nonempty)
    (border : ∀ ⦃i j⦄, i ∈ s → G.Adj i j → j ∉ s → j ∈ b) :
    ∃ i ∈ s, ∃ j, Corner R z i j ∧ Corner R z j v := by
  classical
  let := Fintype.ofFinite W
  have zv := ((star z).mpr mz).symm
  obtain ⟨i,mi⟩ := Finset.card_pos.mp (positive_runs geo a
    ⟨v,mem_spokesIn.mpr ⟨Finset.mem_compl.mpr out,zv⟩⟩)
  obtain ⟨ins,j,c,n⟩ := mem_starts.mp mi
  have vj := (star j).mpr (border ins (Corner.rotate R geo.triangular c).1 n)
  refine ⟨i,ins,j,c,?_⟩
  rcases geo.triangle_facial _ _ _ zv vj c.2.1.symm with k|k
  · exact (out (corner_left_unique c k ▸ ins)).elim
  exact k

omit geo [G.LocallyFinite] [Fintype W] in
theorem single_shore [Finite W] (a : 2 ≤ s.card) (e : ∀ i ∈ s, i ∉ b)
    (c : G.Preconnected) (star : ∀ i, G.Adj v i ↔ i ∈ b)
    (border : ∀ ⦃i j⦄, i ∈ s → G.Adj i j → j ∉ s → j ∈ b) :
    ∃ z ∈ b, (spokesIn G (s.erase v) z).Nonempty := by
  let := Fintype.ofFinite W
  have n : (s.erase v).Nonempty := by
    rw [← Finset.card_pos,Finset.card_erase_eq_ite]
    split <;> omega
  have o : s.erase v ≠ Finset.univ := fun h =>
    Finset.notMem_erase v s (h.symm ▸ Finset.mem_univ _)
  obtain ⟨i,mi,j,ij,nj⟩ := exposed c n o
  have no : j ≠ v := fun h => e _ (Finset.mem_of_mem_erase mi)
    ((star i).mp (h ▸ ij.symm))
  exact ⟨j,border (Finset.mem_of_mem_erase mi) ij
    (fun m => nj (Finset.mem_erase.mpr ⟨no,m⟩)),i,mem_spokesIn.mpr ⟨mi,ij.symm⟩⟩

omit [Fintype W] [DecidableEq W] in
theorem clamped [Finite W] (a : 2 ≤ s.card) (d : 2 ≤ t.card) (c : G.Preconnected)
    (apart : ∀ i ∈ s, i ∉ t) (u : ∀ i ∈ s, i ∉ b) (w : ∀ i ∈ t, i ∉ b)
    (bs : ∀ ⦃i j⦄, i ∈ s → G.Adj i j → j ∉ s → j ∈ b)
    (bt : ∀ ⦃i j⦄, i ∈ t → G.Adj i j → j ∉ t → j ∈ b)
    (ss : ∀ x ∈ b, (spokesIn G s x).Nonempty)
    (tt : ∀ x ∈ b, (spokesIn G t x).Nonempty)
    (star : ∀ i, G.Adj v i ↔ i ∈ b) : False := by
  classical
  have claim : ∃ z ∈ b, (spokesIn G (s.erase v) z).Nonempty ∧
      (spokesIn G (t.erase v) z).Nonempty := by
    by_cases h : v ∈ s
    · obtain ⟨z,mz,q⟩ := single_shore a u c star bs
      exact ⟨z,mz,q,by rw [Finset.erase_eq_of_notMem (apart v h)]; exact tt z mz⟩
    obtain ⟨z,mz,q⟩ := single_shore d w c star bt
    exact ⟨z,mz,by rw [Finset.erase_eq_of_notMem h]; exact ss z mz,q⟩
  have retain (f : Finset W) (out : ∀ i ∈ f, i ∉ b)
      (k : ∀ ⦃i j⦄, i ∈ f → G.Adj i j → j ∉ f → j ∈ b) :
      ∀ ⦃i j⦄, i ∈ f.erase v → G.Adj i j → j ∉ f.erase v → j ∈ b := by
    intro i j mi e n
    have m := Finset.mem_of_mem_erase mi
    have ne : j ≠ v := fun h => out i m ((star i).mp (h ▸ e.symm))
    exact k m e (fun l => n (Finset.mem_erase.mpr ⟨ne,l⟩))
  obtain ⟨z,mz,hs,ht⟩ := claim
  obtain ⟨i,mi,j,l,q⟩ := turn_to geo star mz (Finset.notMem_erase _ _) hs (retain s u bs)
  obtain ⟨x,mx,y,g,h⟩ := turn_to geo star mz (Finset.notMem_erase _ _) ht (retain t w bt)
  obtain rfl := corner_left_unique q h
  obtain rfl := corner_left_unique l g
  exact apart _ (Finset.mem_of_mem_erase mi) (Finset.mem_of_mem_erase mx)

end
end FourColor.Augment.Local.Port.Dual.Moment.Pentads.Curvature.Fringe
