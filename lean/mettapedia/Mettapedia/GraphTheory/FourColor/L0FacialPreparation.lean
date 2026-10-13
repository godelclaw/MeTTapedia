import Mettapedia.GraphTheory.FourColor.KempePassiveCut
import Mettapedia.GraphTheory.FourColor.KempeDefectFaceBalanceNative
import Mettapedia.GraphTheory.FourColor.FullereneL0ColourContract

/-! # A literal hexagonal preparation for L₀ reconstruction

An alternating colouring of the first actual hexagon supplies the passive
region, for every proper field on this exterior. Absolute class minima
therefore satisfy the uniform majority bound at this face. The separate
source replay identifies the initial field below as a global minimum;
the kernel statement makes no field-enumeration or minimality claim.

For this proper path input, a boundary-fixed phase in that hexagon followed
by one actual open component switch supplies a literal rim completion.
Its defect counts are 22, 24 and 27. This is a geometric preparation and
reconstruction consumer, not a global successful-selection theorem.
-/

namespace Mettapedia.GraphTheory.FourColor.L0FacialPreparation

open Color FullereneL0ColourContract KempeDefectCutLawNative
open KempeDefectCutLaw KempeDefectObservationNative
open KempeChainCertificate IncidenceKempeSwitch GoertzelV24ForkInterfaceSupport

def faceEdge (i : Fin 6) : Edge :=
  ⟨(KempeDefectFaceBalanceNative.hexagon 0 i).val, by omega⟩

def regionVertices : Finset Vertex := {0,1,11,12,13,16}
def region (v : Vertex) : Bool := decide (v ∈ regionVertices)

def SameSide (e : Edge) : Prop :=
  ∀ u ∈ inc e, ∀ v ∈ inc e, region u = region v

/-- Every edge crossing this region meets two distinct edges of its actual
facial hexagon. This finite chart checks geometry, not colouring choices. -/
theorem crossing_geometry : ∀ e : Edge, SameSide e ∨
    ∃ i j : Fin 6,
      (graph inc Finset.univ).Adj (faceEdge i) (faceEdge j) ∧
      (graph inc Finset.univ).Adj e (faceEdge i) ∧
      (graph inc Finset.univ).Adj e (faceEdge j) := by
  unfold SameSide
  decide +kernel

private theorem third_not_active (a b c r s : Fin 3)
    (ha : a = r ∨ a = s) (hb : b = r ∨ b = s)
    (different : a ≠ b) (first : c ≠ a) (second : c ≠ b) :
    ¬ (c = r ∨ c = s) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all

/-- Alternation at the actual face forces all active edges to remain on
one side. No favourable exterior component is supplied as a hypothesis. -/
theorem face_passive (C : Field) (r s : Fin 3)
    (alternates : ∀ i, C (faceEdge i) = r ∨ C (faceEdge i) = s) :
    KempePassiveCut.Passive C r s region := by
  intro e _ active
  rcases crossing_geometry e with same | ⟨i,j,ij,ei,ej⟩
  · exact same
  · exact (third_not_active _ _ _ _ _ (alternates i) (alternates j)
      (C.valid ij) (C.valid ei) (C.valid ej) active).elim

theorem region_cut_size : cutSize Finset.univ ends region = 6 := by decide +kernel

/-- One supply of passive geometry serves every proper alternating face
field and every absolute minimum of its complete physical Kempe class. -/
theorem minimum_face_bound (C : Field) (r s : Fin 3) (different : r ≠ s)
    (alternates : ∀ i, C (faceEdge i) = r ∨ C (faceEdge i) = s)
    (minimum : ∀ D : Field, Nonempty (History C D) →
      count Finset.univ ends (orientation star C) ≤ count Finset.univ ends (orientation star D)) :
    cutDefects Finset.univ ends (orientation star C) region ≤ 3 := by
  have lower := KempePassiveCut.minimum_cut_bound C r s region
    star star_data.1 star_data.2.1 star_data.2.2
    (face_passive C r s alternates) different Finset.univ ends minimum
  rw [region_cut_size] at lower
  omega

def inputAssignment : Edge → Fin 3 :=
  ![0,1,2,1,2,1,2,0,2,2,1,0,1,0,0,2,2,1,0,2,2,0,1,0,2,1,2,2,0,1,0,2,0,1,2,0,1,0,1,1,0,2,1,1,0,1,2,1,0,2,0,0,2,2,1,0,1]

theorem input_proper : Proper inc Finset.univ inputAssignment := by decide +kernel

def initial : Field := colouring inc Finset.univ inputAssignment input_proper

theorem input_alternates : ∀ i, initial (faceEdge i) = 0 ∨ initial (faceEdge i) = 1 := by
  decide +kernel

theorem input_passive : KempePassiveCut.Passive initial 0 1 region :=
  face_passive initial 0 1 input_alternates

def preparedAssignment (e : Edge) : Fin 3 :=
  if (inc e ∩ regionVertices).Nonempty then Equiv.swap 0 1 (inputAssignment e)
  else inputAssignment e

def prepared : Field := colouring inc Finset.univ preparedAssignment (by decide +kernel)

/-- The executable face preparation is the uniform geometric phase. -/
theorem prepared_eq_phase : prepared = KempePassiveCut.phase initial 0 1 region input_passive := by
  apply DFunLike.ext
  intro e
  have same : KempePassiveCut.selected (inc := inc) (retained := Finset.univ) region e ↔
      (inc e ∩ regionVertices).Nonempty := by
    simp [KempePassiveCut.selected, region, Finset.nonempty_def]
  change preparedAssignment e = KempePassiveCut.assignment initial 0 1 region e
  simp only [preparedAssignment, KempePassiveCut.assignment, same]
  rfl

def portEdge (p : Fin 6) : Edge := ⟨51 + p.val, by omega⟩
def boundary : Set Edge := {e | ∃ p, e = portEdge p}

theorem ports_outside : ∀ p : Fin 6, ∀ v ∈ inc (portEdge p), region v = false := by
  decide +kernel

/-- Each primitive component in the preparatory history avoids all six
ports, rather than merely having a boundary-fixed final colouring. -/
theorem preparation_avoids_boundary :
    Relation.ReflTransGen ((graph inc Finset.univ).KempeStepAvoiding boundary)
      initial prepared := by
  rw [prepared_eq_phase]
  apply KempePassiveCut.avoiding initial 0 1 region input_passive boundary
  rintro e ⟨p,rfl⟩
  exact ports_outside p

theorem preparation_history : Nonempty (History initial prepared) := by
  rw [prepared_eq_phase]
  exact KempePassiveCut.physical initial 0 1 region input_passive

def faceComponent : (initial.bicoloredSubgraph 0 1).ConnectedComponent :=
  (initial.bicoloredSubgraph 0 1).connectedComponentMk ⟨0, Or.inl rfl⟩

theorem preparation_is_actual : prepared = initial.swapOnKempeComponent 0 1 faceComponent := by
  apply DFunLike.ext
  intro e
  rw [initial.swap_apply_of_chain 0 1 faceComponent [0,1,21,22,23,3]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide : (0 : Edge) ∈ [0,1,21,22,23,3])
    (initial.mem_kempeComponentSet_self (Or.inl rfl)) e]
  revert e
  decide +kernel

def followingAssignment (e : Edge) : Fin 3 :=
  if e ∈ ({3,4,8,24,32,34,37,48,49,50,53,55} : Finset Edge)
  then Equiv.swap 0 2 (prepared e) else prepared e

def repaired : Field := colouring inc Finset.univ followingAssignment (by decide +kernel)

def openComponent : (prepared.bicoloredSubgraph 0 2).ConnectedComponent :=
  (prepared.bicoloredSubgraph 0 2).connectedComponentMk ⟨55, Or.inl rfl⟩

theorem following_is_actual : repaired = prepared.swapOnKempeComponent 0 2 openComponent := by
  apply DFunLike.ext
  intro e
  rw [prepared.swap_apply_of_chain 0 2 openComponent
    [55,8,37,34,32,4,3,24,50,49,48,53]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide : (55 : Edge) ∈ [55,8,37,34,32,4,3,24,50,49,48,53])
    (prepared.mem_kempeComponentSet_self (Or.inl rfl)) e]
  revert e
  decide +kernel

theorem physical_repair : Nonempty (History initial repaired) := by
  obtain ⟨preparation⟩ := preparation_history
  have following : Step prepared repaired := by
    rw [following_is_actual]
    exact .switch prepared 0 2 openComponent
  exact ⟨preparation.append (.cons following (.refl _))⟩

theorem two_switch_history : ∃ h : History initial repaired, h.length = 2 := by
  have first : Step initial prepared := by
    rw [preparation_is_actual]
    exact .switch initial 0 1 faceComponent
  have last : Step prepared repaired := by
    rw [following_is_actual]
    exact .switch prepared 0 2 openComponent
  exact ⟨.cons first (.cons last (.refl _)),rfl⟩

def colour (c : Fin 3) : Color := ![red,blue,purple] c
def word (C : Field) : Word := fun p => colour (C (portEdge p))

theorem path_input : OldExtension (word initial) ![purple,blue,red] := by decide +kernel

theorem literal_rim : NewExtension (word repaired)
    ![blue,red,blue,purple,red,blue,red,purple,purple] := by decide +kernel

/-- The same complete intermediate field is consumed by both histories. -/
theorem compatible_reconstruction :
    Nonempty (History initial repaired) ∧
      OldExtension (word initial) ![purple,blue,red] ∧
      NewExtension (word repaired) ![blue,red,blue,purple,red,blue,red,purple,purple] :=
  ⟨physical_repair,path_input,literal_rim⟩

theorem literal_costs :
    count Finset.univ ends (orientation star initial) = 22 ∧
    count Finset.univ ends (orientation star prepared) = 24 ∧
    count Finset.univ ends (orientation star repaired) = 27 := by decide +kernel

end L0FacialPreparation
