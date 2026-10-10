import Mettapedia.GraphTheory.FourColor.RefinedBeltExterior
import Mettapedia.GraphTheory.FourColor.RefinedCapColouring

/-!
# Genuine colourings of the original two-cap exterior

North and south use the uniform shell construction on the original cells.
The southern panel reflection preserves all internal cap edges. The
complete belt's exterior classification transports the resulting two-cap
witness onto its actual retained darts, with both boundary words read in
the original order. Matching these words through a shortened tube remains
a separate obligation.
-/

namespace Mettapedia.GraphTheory.FourColor.RefinedCapExteriorColouring

open RefinedIcosahedralBelt RefinedIcosahedralRow RefinedIcosahedralSeam
open RefinedBeltTerminalPorts RefinedBeltExterior
open GoertzelV24RotationCutDartDecomposition TubeSlab
open RefinedCapLayerColouring
open Fin.NatCast

noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {k : ℕ} [NeZero k]

def caps (v : FineVertex k) : Prop := v.1.2 = 0 ∨ v.1.2 = 3

/-- Port exclusion agrees exactly with the original cell boundary. -/
theorem port_iff (i : Fin 5) (t : Cell.Triangle k) (s : Fin 3) :
    RefinedCapColouring.IsPort (i,t) s ↔
      TriangularCellSubdivision.Boundary (t,s) ∧ s = 1 := by
  fin_cases s <;> cases h : t.1.1 <;>
    simp [RefinedCapColouring.IsPort,RefinedCapShellGeometry.level,
      TriangularCellSubdivision.Boundary,h]

private theorem port_exits (i : Fin 5) (layer : Fin 4) (d : Cell.Dart k)
    (polar : layer = 0 ∨ layer = 3)
    (hb : TriangularCellSubdivision.Boundary d) (hs : d.2 = 1) :
    ¬ caps ((TriangularRefinement.flip coarse ((i,layer),d)).1,
      (TriangularRefinement.flip coarse ((i,layer),d)).2.1) := by
  have cell : d = TriangularCellSubdivision.boundaryDart 1
      (TriangularCellSubdivision.segment d) := by
    simpa only [hs] using (TriangularCellSubdivision.boundaryDart_segment d hb).symm
  rw [cell,TriangularRefinement.flip_boundary]
  rcases polar with rfl | rfl <;> simp [caps,coarse,coarseFlip]

/-- All non-port fine mates stay in the same original polar layer. -/
theorem mate_layer (i : Fin 5) (layer : Fin 4) (d : Cell.Dart k)
    (polar : layer = 0 ∨ layer = 3)
    (inside : ¬ (TriangularCellSubdivision.Boundary d ∧ d.2 = 1)) :
    (TriangularRefinement.flip coarse ((i,layer),d)).1.2 = layer := by
  rcases d with ⟨t,s⟩
  by_cases hb : TriangularCellSubdivision.Boundary (t,s)
  · rcases polar with rfl | rfl <;> fin_cases s <;>
      simp_all [TriangularRefinement.flip,coarse,coarseFlip]
  · simp [TriangularRefinement.flip,hb]

def reflectSouth (d : FineDart k) : FineDart k := ((-d.1.1,3),d.2)

/-- Reflection identifies the original north and south internal edge mates. -/
theorem south_flip (i : Fin 5) (d : Cell.Dart k)
    (inside : ¬ (TriangularCellSubdivision.Boundary d ∧ d.2 = 1)) :
    TriangularRefinement.flip coarse ((i,3),d) =
      reflectSouth (TriangularRefinement.flip coarse ((-i,0),d)) := by
  rcases d with ⟨t,s⟩
  by_cases hb : TriangularCellSubdivision.Boundary (t,s)
  · fin_cases s <;>
      simp_all [TriangularRefinement.flip,coarse,coarseFlip,reflectSouth,
        sub_eq_add_neg,add_comm]
  · simp [TriangularRefinement.flip,hb,reflectSouth]

def capColour (tn ts : ℕ) (cn cs : Color) (d : FineDart k) : Color :=
  if d.1.2 = 0 then RefinedCapColouring.fineColour tn cn d
  else RefinedCapColouring.fineColour ts cs ((-d.1.1,0),d.2)

/-- A common two-cap witness matches every actual internal exterior edge. -/
theorem capColour_mate (tn ts : ℕ) (cn cs : Color) (d : FineDart k)
    (hd : caps (d.1,d.2.1))
    (hm : caps ((TriangularRefinement.flip coarse d).1,
      (TriangularRefinement.flip coarse d).2.1)) :
    capColour tn ts cn cs (TriangularRefinement.flip coarse d) =
      capColour tn ts cn cs d := by
  rcases d with ⟨⟨i,layer⟩,cell,s⟩
  have inside : ¬ (TriangularCellSubdivision.Boundary (cell,s) ∧ s = 1) := by
    rintro ⟨hb,hs⟩
    exact port_exits i layer (cell,s) hd hb hs hm
  rcases hd with rfl | rfl
  · have same := mate_layer i 0 (cell,s) (Or.inl rfl) inside
    simp only [capColour,same,ite_true]
    exact RefinedCapColouring.internal_mate tn cn (i,cell) s
      (fun h => inside ((port_iff i cell s).mp h))
  · rw [south_flip i (cell,s) inside]
    simp only [capColour,reflectSouth,show (3 : Fin 4) ≠ 0 by decide,
      ite_false,neg_neg]
    change RefinedCapColouring.fineColour ts cs
      (TriangularRefinement.flip coarse ((-i,0),(cell,s))) =
        RefinedCapColouring.fineColour ts cs ((-i,0),(cell,s))
    exact RefinedCapColouring.internal_mate ts cs (-i,cell) s
      (fun h => inside ((port_iff (-i) cell s).mp h))

/-- The original exterior has a genuine colouring for every pair of cap
attachments and nonred seeds; its two seam choices remain explicit. -/
def originalCaps (tn ts : ℕ) (cn cs : Color) (hn : NonRed cn) (hs : NonRed cs) :
    SideColoring (map k) caps where
  color d := capColour tn ts cn cs d.1
  alpha_internal d h := capColour_mate tn ts cn cs d.1 d.2 h
  ne_zero d := by
    unfold capColour
    split_ifs
    · exact RefinedCapColouring.colour_nonzero tn cn hn _ _
    · exact RefinedCapColouring.colour_nonzero ts cs hs _ _
  proper := by
    rintro ⟨⟨c,t,s⟩,hd⟩ ⟨⟨e,u,z⟩,he⟩ same different eq
    change (c,t) = (e,u) at same
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
    by_cases north : c.2 = 0
    · simp only [capColour,north,ite_true] at eq
      have side := RefinedCapColouring.colour_proper tn cn hn (c.1,t) eq
      exact different (Subtype.ext (congrArg (fun s => (c,(t,s))) side))
    · simp only [capColour,north,ite_false] at eq
      have side := RefinedCapColouring.colour_proper ts cs hs (-c.1,t) eq
      exact different (Subtype.ext (congrArg (fun s => (c,(t,s))) side))

section Actual
variable (S : CompleteSlab k) (rotation : S.RotationCompatible)
  (input : ∀ i, (map k).alpha (S.ι (.inr (.inl i))) = (cut.order i).1.1)

/-- Transport the native witness to the actual complete belt's exterior. -/
def actualExterior (tn ts : ℕ) (cn cs : Color) (hn : NonRed cn) (hs : NonRed cs) :
    SideColoring (map k) S.outsideKeep where
  color d := (originalCaps tn ts cn cs hn hs).color
    ⟨d.1,(outsideKeep_iff S rotation input _).mp d.2⟩
  alpha_internal d h := (originalCaps tn ts cn cs hn hs).alpha_internal
    ⟨d.1,(outsideKeep_iff S rotation input _).mp d.2⟩
    ((outsideKeep_iff S rotation input _).mp h)
  ne_zero _d := (originalCaps tn ts cn cs hn hs).ne_zero _
  proper _d _e same different := (originalCaps tn ts cn cs hn hs).proper _ _ same
    (fun eq => different (Subtype.ext (Subtype.mk.inj eq)))

/-- Read the north word on the same ordered source ports. -/
theorem actual_left_word (tn ts : Fin k) (cn cs : Color) (hn : NonRed cn) (hs : NonRed cs)
    (i : Fin (5*k)) :
    (actualExterior S rotation input tn.val ts.val cn cs hn hs).color
      (S.outsidePort (.inl i)).1 =
      if (column (-i)).1.val = 0 ∧ (column (-i)).2 = tn then
        (RefinedCapColouring.colours tn.val cn (k-1)).1
      else if (column (-i)).1.val = 1 ∧ (column (-i)).2 = tn then
        (RefinedCapColouring.colours tn.val cn (k-1)).2 else red := by
  change capColour tn.val ts.val cn cs (S.outsidePort (.inl i)).1.1 = _
  rw [show (S.outsidePort (.inl i)).1.1 = capDart (column (-i)).1 (column (-i)).2
    from (input i).trans (order_dart i)]
  change RefinedCapColouring.fineColour tn.val cn
    (( (column (-i)).1,0),TriangularCellSubdivision.boundaryDart 1 (column (-i)).2) = _
  exact RefinedCapColouring.original_boundary tn cn _ _

/-- Read the southern word with its original panel reflection and segment reversal. -/
theorem actual_right_word (tn ts : Fin k) (cn cs : Color) (hn : NonRed cn) (hs : NonRed cs)
    (i : Fin (5*k)) :
    (actualExterior S rotation input tn.val ts.val cn cs hn hs).color
      (S.outsidePort (.inr i)).1 =
      if (-(column (-i-(k : Fin (5*k)))).1).val = 0 ∧
          TriangularCellSubdivision.reverse (column (-i-(k : Fin (5*k)))).2 = ts then
        (RefinedCapColouring.colours ts.val cs (k-1)).1
      else if (-(column (-i-(k : Fin (5*k)))).1).val = 1 ∧
          TriangularCellSubdivision.reverse (column (-i-(k : Fin (5*k)))).2 = ts then
        (RefinedCapColouring.colours ts.val cs (k-1)).2 else red := by
  change capColour tn.val ts.val cn cs (S.outsidePort (.inr i)).1.1 = _
  rw [complete_outside_port S rotation input i]
  simp only [capColour,show (3 : Fin 4) ≠ 0 by decide,ite_false]
  exact RefinedCapColouring.original_boundary ts cs _ _

end Actual

end
end Mettapedia.GraphTheory.FourColor.RefinedCapExteriorColouring
