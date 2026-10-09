import MettapediaFourColor.NearLinearDiamondRepair
import MettapediaFourColor.PhysicalKempeBoundary
import Mettapedia.GraphTheory.FourColor.BranchedCornerDual

/-! # Reusing the diamond repair at the branched patch's shared corner

The thirteen cubic stars, two original chords and seven ordered ports have
the exact D0001 dual graph. Cyclic triangle turns and all four internal
degrees are checked against the pinned source. A repaired dual colouring
transports to one complete proper patch witness, retaining its original
eight-port restriction and the same compatible insertion history.

The exterior relation is required to be Kempe-closed. This module does not
derive that premise from a seven-port exterior, produce an executable repair
history, or establish geometric occurrence supply. The common diamond
certificate is reused; no new catalogue reduction is credited.
-/

namespace FourColor.BranchedCornerDiamond

open Mettapedia.GraphTheory.FourColor
open GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle
open NearLinearDiamondData KempeBoundarySplit PhysicalKempeBoundary

/-- Identity labels preserve every dual edge, including the ordered ring. -/
def sourceIso : BranchedCornerDual.dual ≃g input0001.graph where
  toEquiv := Equiv.refl _
  map_rel_iff' := by decide +kernel

/-- Every original cyclic cubic star follows a triangle of the source rotation. -/
theorem source_triangle_turns : ∀ v : Fin 13, ∀ s : Fin 3, ∃ shift : Fin 6,
    ((stars0001 (BranchedCornerDual.corner v (s+1))).rotate shift.val).take 2 =
      [BranchedCornerDual.corner v s,BranchedCornerDual.corner v (s+2)] := by
  decide +kernel

theorem source_degrees : ∀ v : Fin 4,
    (Finset.univ.filter (fun w => BranchedCornerDual.dual.Adj
      ⟨7+v.val,by omega⟩ w)).card = (![5,6,5,5] : Fin 4 → ℕ) v := by
  decide +kernel

theorem source_boundary : input0001.boundary =
    List.ofFn (fun p : Fin 7 => p.castLE (by decide)) := by decide +kernel

def sourceColouring (k : input0001.graph.Coloring Color) :
    BranchedCornerDual.dual.Coloring Mettapedia.GraphTheory.FourColor.Color :=
  SimpleGraph.coloringCongr sourceIso.symm palette k

def sourceField (k : input0001.graph.Coloring Color) :
    PortTangle.Coloring BranchedCornerDual.patch :=
  BranchedCornerDual.field (sourceColouring k)

theorem sourceField_proper (k : input0001.graph.Coloring Color) :
    IsProper (sourceField k) := BranchedCornerDual.field_proper _

def encode (c : PortTangle.Coloring BranchedCornerDual.patch) : List Color :=
  List.ofFn (fun p => palette.symm (word c p))

/-- The boundary correspondence preserves the source's order without rotation. -/
theorem sourceField_trace (k : input0001.graph.Coloring Color) :
    encode (sourceField k) = trace (input0001.boundary.map k) := by
  rw [source_boundary]
  change List.ofFn (fun p : Fin 7 =>
    palette.symm (palette (k (BranchedCornerDual.portFaces p).1) +
      palette (k (BranchedCornerDual.portFaces p).2))) = _
  have sum (a b : Color) : palette.symm (palette a + palette b) = a+b := by
    change palette.symm (paletteAdd a + paletteAdd b) = a+b
    rw [← paletteAdd.map_add]
    exact palette.symm_apply_apply _
  simp_rw [sum]
  simp only [List.map_ofFn]
  rw [trace_eq_zipWith]
  simp [BranchedCornerDual.portFaces,List.ofFn_succ,List.rotate_cons_succ]

open Mettapedia.GSLT.Ultrainfinite

/-- Universal terminal witness transport against the supplied joint exterior
relation. Actual component histories require an additional physical consumer. -/
theorem compatible_repair (et : List Color) (hlen : et.length = 7)
    (hzero : (0 : Color) ∉ et) (hsum : et.sum = 0)
    (Q : List Color → Prop) (closed : KempeClosed Q) (outside : Q et) :
    ∃ k : input0001.graph.Coloring Color,
      IsProper (sourceField k) ∧ Q (encode (sourceField k)) ∧
      IsProper (BranchedCornerDual.restrict (sourceField k)) ∧
      word (BranchedCornerDual.restrict (sourceField k)) =
        BranchedCornerDual.originalWord (sourceField k) ∧
      DiamondInsertionGSLT.semantics.Supports NearLinearDiamondRepair.insertionRoute
        (NearLinearDiamondRepair.insertionStart (NearLinearDiamondRepair.fourColors k))
        (NearLinearDiamondRepair.insertionEnd (NearLinearDiamondRepair.fourColors k)) := by
  obtain ⟨es,k,htrace,hQ,history⟩ :=
    NearLinearDiamondRepair.compatible_repair0001 et hlen hzero hsum Q closed outside
  have proper := sourceField_proper k
  refine ⟨k,proper,?_,BranchedCornerDual.restrict_proper _ proper,
    BranchedCornerDual.restrict_word _,history⟩
  rw [sourceField_trace,← htrace]
  exact hQ

end FourColor.BranchedCornerDiamond
