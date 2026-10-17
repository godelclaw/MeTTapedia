import Mettapedia.GraphTheory.FourColor.L0WiredCapPhysicalStep

/-! # The alternating cap supplies the two starting observations

Proper stars force every off-cycle cap colour. The same literal smaller
path field then forces the remaining three outside colours, with only the
order of the two leaf colours undetermined. The complete shared field is
read throughout; no compatible colouring is selected as a hypothesis.
-/

namespace Mettapedia.GraphTheory.FourColor.L0WiredCapSource

open Color FullereneL0ColourContract
open GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle
open L0WiredCapFinite L0WiredCapPolicy L0WiredCapTangle L0WiredCapPhysical

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

def boundaryEdge : Fin 8 → Fin 14 := ![0,3,5,7,8,9,11,2]
def alternating : Fin 8 → Color := ![red,blue,red,blue,red,blue,red,blue]
def sourceField : Fin 14 → Color :=
  ![red,purple,blue,blue,purple,red,purple,blue,red,blue,purple,red,purple,purple]
def freeWord (k : Fin 2) : Fin 3 → Color :=
  if k=0 then ![purple,blue,red] else ![blue,purple,red]
def sourceObservation (k : Fin 2) (i : Obs) : Color :=
  if h : i.val < 14 then sourceField ⟨i.val,h⟩ else
    ![purple,purple,freeWord k 0,freeWord k 1,freeWord k 2,purple,purple]
      ⟨i.val-14,by omega⟩

def initialProfile (k : Fin 2) : Profile :=
  ⟨byte L0WiredCapData.initialProfileData k.val % 36,Nat.mod_lt _ (by decide)⟩

theorem initialProfile_correct : ∀ (k : Fin 2) (i : Obs),
    palette (gauge 1 (observation (initialProfile k) i)) = sourceObservation k i := by
  decide +kernel

private theorem missing_purple : ∀ x : Color,
    x ≠ 0 → x ≠ red → x ≠ blue → x = purple := by decide +kernel

theorem missing_colour (c : Coloring cap) (proper : IsProper c)
    (v : Fin 7) (i r b : Fin 3) (ir : i ≠ r) (ib : i ≠ b)
    (red_read : field c (star v r) = red) (blue_read : field c (star v b) = blue) :
    field c (star v i) = purple := by
  apply missing_purple _ (proper.1 (representative _))
  · intro same
    exact ir (proper_field c proper v (same.trans red_read.symm))
  · intro same
    exact ib (proper_field c proper v (same.trans blue_read.symm))

/-- Properness supplies all six off-boundary observations, including the
literal forced wire. The boundary colours are the only supplied cap colours. -/
theorem field_forced (c : Coloring cap) (proper : IsProper c)
    (boundary : ∀ i, field c (boundaryEdge i) = alternating i) : field c = sourceField := by
  have h0 := boundary 0
  have h1 := boundary 1
  have h2 := boundary 2
  have h3 := boundary 3
  have h4 := boundary 4
  have h5 := boundary 5
  have h6 := boundary 6
  have h7 := boundary 7
  have p0 := missing_colour c proper 0 1 0 2 (by decide) (by decide) h0 h7
  have p1 := missing_colour c proper 1 2 0 1 (by decide) (by decide) h0 h1
  have p2 := missing_colour c proper 2 2 1 0 (by decide) (by decide) h2 h1
  have p4 := missing_colour c proper 4 2 0 1 (by decide) (by decide) h4 h5
  have p5 := missing_colour c proper 5 2 1 0 (by decide) (by decide) h6 h5
  have p6 := missing_colour c proper 6 2 1 0 (by decide) (by decide) h6 h7
  funext i
  fin_cases i <;> simp_all [sourceField,boundaryEdge,alternating,L0WiredCapFinite.star]

private theorem leaf_readings : ∀ a b t : Color,
    OldExtension ![blue,purple,a,b,t,red] ![purple,blue,red] →
      ∃ k : Fin 2, ![a,b,t] = freeWord k := by
  decide +kernel

variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
  (E : PortTangle V I (Fin 4 ⊕ Fin 3))

theorem seam_colour (c : Coloring (composite E)) (k : Fin 4) :
    word (restrict₂ cap E c) (.inl k) = word (restrict₁ cap E c) (.inr k) := by
  exact c.invariant (.inr (.inl k))

/-- The two starting profiles are supplied from actual boundary and path
readings. Neither profile is assumed to be repairable here. -/
theorem starting_profile (c : Coloring (composite E)) (proper : IsProper c)
    (boundary : ∀ i, field (restrict₁ cap E c) (boundaryEdge i) = alternating i)
    (path : OldExtension (L0RimCoclosure.orderedWord nativeOrder c) ![purple,blue,red]) :
    ∃ k : Fin 2, Realizes E c (initialProfile k) 1 := by
  have forced := field_forced (restrict₁ cap E c) (isProper_restrict₁ cap E proper) boundary
  let w := L0RimCoclosure.orderedWord nativeOrder c
  have w0 : w 0 = blue := congrFun forced 7
  have w1 : w 1 = purple := congrFun forced 10
  have w5 : w 5 = red := congrFun forced 5
  have shape : w = ![blue,purple,w 2,w 3,w 4,red] := by
    funext p
    fin_cases p
    · exact w0
    · exact w1
    · rfl
    · rfl
    · rfl
    · exact w5
  obtain ⟨k,free⟩ := leaf_readings (w 2) (w 3) (w 4) (by rwa [← shape])
  have outside (p : Fin 7) :
      word (restrict₂ cap E c) (outsideOrder p) =
        ![purple,purple,freeWord k 0,freeWord k 1,freeWord k 2,purple,purple] p := by
    fin_cases p
    · exact (seam_colour E c 0).trans (congrFun forced 13)
    · exact (seam_colour E c 1).trans (congrFun forced 12)
    · exact congrFun free 0
    · exact congrFun free 1
    · exact congrFun free 2
    · exact (seam_colour E c 2).trans (congrFun forced 6)
    · exact (seam_colour E c 3).trans (congrFun forced 4)
  refine ⟨k,?_⟩
  intro i
  rw [initialProfile_correct]
  unfold sourceObservation
  split
  · rename_i small
    exact (observation_known E c ⟨i.val,small⟩).trans (congrFun forced _)
  · rename_i large
    have bound : i.val-14 < 7 := by omega
    let q : Fin 7 := ⟨i.val-14,bound⟩
    have eq : (⟨14+q.val,by omega⟩ : Obs) = i := by
      apply Fin.ext
      change 14+(i.val-14) = i.val
      omega
    calc
      actualObservation E c i = actualObservation E c ⟨14+q.val,by omega⟩ :=
        (congrArg (actualObservation E c) eq).symm
      _ = word (restrict₂ cap E c) (outsideOrder q) := observation_outside E c q
      _ = _ := outside q

end
end Mettapedia.GraphTheory.FourColor.L0WiredCapSource
