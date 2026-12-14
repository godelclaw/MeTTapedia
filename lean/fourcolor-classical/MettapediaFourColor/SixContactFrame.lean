import MettapediaFourColor.SixContactTurns

/-!
# Recognizing all eighteen positions from the actual ring

At each centre the link now reads
  previous, shared here, next, shared ahead, private, shared behind.
The eighteen labels cover every vertex. Cardinality makes them distinct.
A shared vertex has five known neighbours, so the two private vertices
on its link must meet. This supplies every edge of the periodic construction.
-/
namespace FourColor.SixContactCycle

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open FiveRimSaturation OriginalMatchedWheelColouring FiveSixCoverage
open ContactBelt
noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (rot : Data G) (sph : SphericalSixStarSupply.Sphere G rot)
  (deg : ∀ v, G.degree v = 5 ∨ G.degree v = 6)
  {P : Row G} (absent : ¬ HasMatchedSix rot) (filled : Filled G)
  (T : ∀ i, Turn P i)

abbrev Label := Fin 3 × Fin 6
abbrev C (i : Fin 6) : Label := (0,i)
abbrev H (i : Fin 6) : Label := (1,i)
abbrev A (i : Fin 6) : Label := (2,i)

def read (u : Label) : V := ![P.c,shared T,tip T] u.1 u.2

def role (u : Label) : Site 6 := ![Site.centre,fun _ => Site.shared,Site.tip] u.1 u.2

def row (i : Fin 6) : Finset Label :=
  {C (i-1),H i,C (i+1),H (i+1),A i,H (i-1)}

include sph deg absent filled in
theorem centres (i : Fin 6) (v : V) (e : G.Adj (P.c i) v) :
    ∃ u ∈ row i, read T u = v := by
  obtain ⟨j,rfl⟩ := (T i).cover v e
  have pair := flanks rot sph deg absent filled T i
  fin_cases j
  · exact ⟨C (i-1),by simp [row],(T i).start.symm⟩
  · exact ⟨H i,by simp [row],rfl⟩
  · exact ⟨C (i+1),by simp [row],(T i).stop.symm⟩
  · exact ⟨H (i+1),by simp [row],pair.1.symm⟩
  · exact ⟨A i,by simp [row],rfl⟩
  · exact ⟨H (i-1),by simp [row],pair.2.symm⟩

include sph deg absent filled in
theorem complete (size : Fintype.card V = 18) (contact : ∀ v, ∃ w, G.Adj v w ∧ G.degree w = 6) :
    Function.Bijective (read T) := by
  have sub : Finset.univ.image P.c ⊆ sixes G := by
    intro x h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact (mem_sixes _).mpr (P.six i)
  have eq := Finset.eq_of_subset_of_card_le sub (by
    rw [Finset.card_image_of_injective _ P.inj,Finset.card_univ,Fintype.card_fin,
      sixes,Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,
      SphericalSixStarSupply.defects_twelve G rot sph deg,size])
  refine (Fintype.bijective_iff_surjective_and_card _).mpr ⟨?_,by simp [Label,size]⟩
  intro v
  obtain ⟨w,e,six⟩ := contact v
  have hw := (mem_sixes w).mpr six
  rw [← eq] at hw
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hw
  obtain ⟨u,_,h⟩ := centres rot sph deg absent filled T i v e.symm
  exact ⟨u,h⟩

include sph deg absent filled in
theorem middle (i : Fin 6) :
    G.Adj (tip T i) (shared T (i-1)) ∧ G.Adj (tip T i) (shared T (i+1)) := by
  have h := flanks rot sph deg absent filled T i
  rw [← h.2,← h.1]
  exact ⟨((T i).ring 4 5).mpr (by decide),((T i).ring 4 3).mpr (by decide)⟩

include sph deg absent filled in
theorem across (inj : Function.Injective (read T)) (i : Fin 6) :
    G.Adj (tip T (i-1)) (tip T (i+1)) := by
  have first : G.Adj (tip T (i-1)) (shared T i) := by
    simpa using (middle rot sph deg absent filled T (i-1)).2
  have last : G.Adj (tip T (i+1)) (shared T i) := by
    simpa using (middle rot sph deg absent filled T (i+1)).1
  obtain ⟨_,x,_,e,_,unique⟩ := fifth rot sph deg ((T i).five 1 (by decide) (by decide) deg)
    first.symm (left T i) ((T i).adj 1).symm (right T i) ((T (i-1)).adj 4).symm
    (P.back i).symm (P.step i)
    (inj.ne (show C i ≠ A (i-1) by simp [C,A]))
    (P.inj.ne (by fin_cases i <;> decide))
  have eq := unique _ last.symm
    (inj.ne (show A (i+1) ≠ A (i-1) by fin_cases i <;> decide))
    (inj.ne (show A (i+1) ≠ C (i-1) by simp [C,A]))
    (inj.ne (show A (i+1) ≠ C i by simp [C,A]))
    (inj.ne (show A (i+1) ≠ C (i+1) by simp [C,A]))
  exact eq.symm ▸ e

def aroundShared (i : Fin 6) : Finset Label :=
  {C (i-1),C i,C (i+1),A (i-1),A (i+1)}

def aroundTip (i : Fin 6) : Finset Label :=
  {C i,H (i-1),H (i+1),A (i-2),A (i+2)}

def around (u : Label) : Finset Label := ![row,aroundShared,aroundTip] u.1 u.2

private theorem role_check : ∀ u : Label, ∀ v ∈ around u, allowed (role u) (role v) := by
  decide

omit [DecidableEq V] in
private theorem saturated (inj : Function.Injective (read T)) (x : V)
    (five : G.degree x = 5) (S : Finset Label) (card : S.card = 5)
    (edges : ∀ u ∈ S, G.Adj x (read T u)) (v : V) (e : G.Adj x v) :
    ∃ w ∈ S, read T w = v := by
  classical
  have eq : S.image (read T) = G.neighborFinset x := by
    apply Finset.eq_of_subset_of_card_le
    · intro w hw
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hw
      exact (G.mem_neighborFinset _ _).mpr (edges u hu)
    rw [Finset.card_image_of_injective _ inj,SimpleGraph.card_neighborFinset_eq_degree,five,card]
  have h := (G.mem_neighborFinset _ _).mpr e
  rw [← eq] at h
  exact Finset.mem_image.mp h

include sph deg absent filled in
theorem neighbours (inj : Function.Injective (read T)) (u : Label) (v : V)
    (e : G.Adj (read T u) v) : ∃ w ∈ around u, read T w = v := by
  obtain ⟨k,i⟩ := u
  fin_cases k
  · exact centres rot sph deg absent filled T i _ e
  · apply saturated T inj (shared T i) ((T i).five 1 (by decide) (by decide) deg)
      (aroundShared i) (by fin_cases i <;> decide) _ v e
    intro w hw
    simp only [aroundShared,Finset.mem_insert,Finset.mem_singleton] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl
    · exact left T i
    · exact ((T i).adj 1).symm
    · exact right T i
    · change G.Adj (shared T i) (tip T (i-1))
      simpa only [sub_add_cancel] using (middle rot sph deg absent filled T (i-1)).2.symm
    · change G.Adj (shared T i) (tip T (i+1))
      simpa only [add_sub_cancel_right] using (middle rot sph deg absent filled T (i+1)).1.symm
  · apply saturated T inj (tip T i) ((T i).five 4 (by decide) (by decide) deg)
      (aroundTip i) (by fin_cases i <;> decide) _ v e
    intro w hw
    simp only [aroundTip,Finset.mem_insert,Finset.mem_singleton] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl
    · exact ((T i).adj 4).symm
    · exact (middle rot sph deg absent filled T i).1
    · exact (middle rot sph deg absent filled T i).2
    · have h := (across rot sph deg absent filled T inj (i-1)).symm
      rw [sub_add_cancel,show i-1-1 = i-2 by fin_cases i <;> decide] at h
      exact h
    · have h := across rot sph deg absent filled T inj (i+1)
      rw [add_sub_cancel_right,show i+1+1 = i+2 by fin_cases i <;> decide] at h
      exact h

include sph deg absent filled in
theorem positions (inj : Function.Injective (read T)) (u v : Label)
    (e : G.Adj (read T u) (read T v)) : v ∈ around u := by
  obtain ⟨w,hw,he⟩ := neighbours rot sph deg absent filled T inj u _ e
  exact inj he ▸ hw

include sph deg absent filled in
theorem recognize (size : Fintype.card V = 18) (contact : ∀ v, ∃ w, G.Adj v w ∧ G.degree w = 6)
    (P : Row G) : Nonempty (Frame G 6) := by
  let T (i) := Classical.choice (turn rot sph deg P absent i)
  have bij := complete rot sph deg absent filled T size contact
  let B := Equiv.ofBijective _ bij
  let site (v : V) := role (B.symm v)
  have readback (u : Label) : site (read T u) = role u := congrArg role (B.symm_apply_apply u)
  refine ⟨by decide,P.c,site,fun i => readback (C i),?_,?_,?_,?_,⟨_,readback (H 0)⟩,?_⟩
  · intro v i h
    obtain ⟨⟨k,j⟩,rfl⟩ := bij.2 v
    rw [readback] at h
    fin_cases k <;> simp [role] at h
    subst j
    rfl
  · intro i j h
    have eq := (by decide : ∀ a b : Fin 6, a.val + 1 = b.val ∨ a.val + 1 = b.val + 6 →
      b = a+1) i j h
    exact eq.symm ▸ P.step i
  · intro v i h
    obtain ⟨⟨k,j⟩,rfl⟩ := bij.2 v
    rw [readback] at h
    fin_cases k <;> try contradiction
    have eq : j = i := Site.tip.inj h
    subst j
    exact ((T i).adj 4).symm
  · intro v h
    obtain ⟨⟨k,j⟩,rfl⟩ := bij.2 v
    rw [readback] at h
    fin_cases k <;> simp [role] at h
    exact ⟨j-1,j+1,by fin_cases j <;> decide,left T j,right T j⟩
  · intro x y e
    obtain ⟨u,rfl⟩ := bij.2 x
    obtain ⟨v,rfl⟩ := bij.2 y
    rw [readback,readback]
    exact role_check u v (positions rot sph deg absent filled T bij.1 u v e)

end
end FourColor.SixContactCycle
