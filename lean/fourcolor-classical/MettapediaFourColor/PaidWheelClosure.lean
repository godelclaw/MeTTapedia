import MettapediaFourColor.NativePaidEarBatch
import MettapediaFourColor.FourEarTerminalContinuation
import MettapediaFourColor.FiveEarFlexibleContinuation

/-!
# Closed colourings of both actual joint wheel continuations

The paired-terminal quotient supplies two disjoint paid ears; the flexible
quotient supplies one. The uniform paid batch enters the closed eight-odd
domain. Its whole field reconstructs the wheel and then every originally
deleted ear. Neither complete parent retains a smaller-colouring premise.
The finite checks identify actual vertices and edges, not colourings.
-/
namespace FourColor.PaidWheelClosure
open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

namespace Paired
open PairedTerminalWheelAdmitted
local notation "R" => rotation.toRotationSystem

def selected : Finset V := {17,18}
def payment (u : selected) : V := if u.val = 17 then 8 else 9
def other (u : selected) : V := if u.val = 17 then 12 else 13

def data : NativePaidEarBatch.Data R core where
  selected := selected
  core_kept := by decide +kernel
  three := by simp_rw [native_degree,degree_length]; decide +kernel
  independent := by rw [native_primal]; decide +kernel
  near := by rw [native_primal]; decide +kernel
  payment := payment
  other := other
  payment_away := by decide +kernel
  payment_edge := by rw [native_primal]; decide +kernel
  paid := by simp_rw [native_degree,degree_length]; decide +kernel
  cover := by rw [native_primal]; decide +kernel
  separated := by rw [native_primal]; decide +kernel

theorem paid_count : data.selected.card = 2 := by decide +kernel

theorem child_darts (F : NativeEarBatch.Form R data.selected) : Nat.card F.map.D = 102 := by
  have drop := NativePaidEarBatch.dart_count R core data F
  have count : Nat.card (R).D = 114 := by
    change Nat.card graph.Dart = 114
    rw [Nat.card_eq_fintype_card,darts]
  rw [paid_count,count] at drop
  omega

theorem child_vertices (F : NativeEarBatch.Form R data.selected) : Nat.card F.Vertex = 19 := by
  have count := NativePaidEarBatch.vertex_count R core data F
  rw [paid_count] at count
  change Nat.card F.Vertex + 2 = 21 at count
  omega

def originalDart (F : NativeEarBatch.Form R data.selected) (d : F.map.D) :
    FourEarTerminalContinuation.graph.Dart :=
  FourEarTerminalContinuation.dartProjection (F.projection d)

theorem original_dart_injective (F : NativeEarBatch.Form R data.selected) :
    Function.Injective (originalDart F) :=
  FourEarTerminalContinuation.dart_projection_injective.comp F.injective

theorem original_dart_edge (F : NativeEarBatch.Form R data.selected) (d : F.map.D) :
    originalDart F (F.map.alpha d) = (originalDart F d).symm := by
  unfold originalDart
  rw [F.edge_preserved]
  exact FourEarTerminalContinuation.dart_projection_edge _

theorem original_dart_count (F : NativeEarBatch.Form R data.selected) :
    Nat.card F.map.D + 132 = Nat.card FourEarTerminalContinuation.graph.Dart := by
  rw [child_darts,Nat.card_eq_fintype_card,FourEarTerminalContinuation.darts]

theorem colourable : graph.Colorable 4 := by
  have colour := NativePaidEarBatch.colourable R core data
    (EulerianSphere.ofSimple rotation sphere)
    (by simpa only [native_degree] using upper)
    (by simpa only [native_primal,native_degree] using remote)
    (by rw [odd_exact,paid_count])
  simpa only [native_primal] using colour

end Paired

namespace Flexible
open FlexibleWheelAdmitted
local notation "R" => rotation.toRotationSystem

def selected : Finset V := {19}

def data : NativePaidEarBatch.Data R core where
  selected := selected
  core_kept := by decide +kernel
  three := by simp_rw [native_degree,degree_length]; decide +kernel
  independent := by rw [native_primal]; decide +kernel
  near := by rw [native_primal]; decide +kernel
  payment := fun _ => 8
  other := fun _ => 13
  payment_away := by decide +kernel
  payment_edge := by rw [native_primal]; decide +kernel
  paid := by simp_rw [native_degree,degree_length]; decide +kernel
  cover := by rw [native_primal]; decide +kernel
  separated := by rw [native_primal]; decide +kernel

theorem paid_count : data.selected.card = 1 := by decide +kernel

theorem child_darts (F : NativeEarBatch.Form R data.selected) : Nat.card F.map.D = 114 := by
  have drop := NativePaidEarBatch.dart_count R core data F
  have count : Nat.card (R).D = 120 := by
    change Nat.card graph.Dart = 120
    rw [Nat.card_eq_fintype_card,darts]
  rw [paid_count,count] at drop
  omega

theorem child_vertices (F : NativeEarBatch.Form R data.selected) : Nat.card F.Vertex = 21 := by
  have count := NativePaidEarBatch.vertex_count R core data F
  rw [paid_count] at count
  change Nat.card F.Vertex + 1 = 22 at count
  omega

def originalDart (F : NativeEarBatch.Form R data.selected) (d : F.map.D) :
    FiveEarFlexibleContinuation.graph.Dart :=
  FiveEarFlexibleContinuation.dartProjection (F.projection d)

theorem original_dart_injective (F : NativeEarBatch.Form R data.selected) :
    Function.Injective (originalDart F) :=
  FiveEarFlexibleContinuation.dart_projection_injective.comp F.injective

theorem original_dart_edge (F : NativeEarBatch.Form R data.selected) (d : F.map.D) :
    originalDart F (F.map.alpha d) = (originalDart F d).symm := by
  unfold originalDart
  rw [F.edge_preserved]
  exact FiveEarFlexibleContinuation.dart_projection_edge _

theorem original_dart_count (F : NativeEarBatch.Form R data.selected) :
    Nat.card F.map.D + 144 = Nat.card FiveEarFlexibleContinuation.graph.Dart := by
  rw [child_darts,Nat.card_eq_fintype_card,FiveEarFlexibleContinuation.darts]

theorem colourable : graph.Colorable 4 := by
  have colour := NativePaidEarBatch.colourable R core data
    (EulerianSphere.ofSimple rotation sphere)
    (by simpa only [native_degree] using upper)
    (by simpa only [native_primal,native_degree] using remote)
    (by rw [odd_exact,paid_count])
  simpa only [native_primal] using colour

end Flexible

def palette : Color ≃ Fin 4 := Fintype.equivFinOfCardEq (by decide : Fintype.card Color = 4)

theorem four_ear_post : PairedTerminalWheelControl.graph.Colorable 4 :=
  PairedTerminalWheelAdmitted.reconstruct
    (PairedTerminalWheelAdmitted.graph.recolorOfEmbedding palette.symm.toEmbedding
      Paired.colourable.some)

theorem five_ear_post : FlexibleWheelControl.graph.Colorable 4 :=
  FlexibleWheelAdmitted.reconstruct
    (FlexibleWheelAdmitted.graph.recolorOfEmbedding palette.symm.toEmbedding
      Flexible.colourable.some)

theorem four_ear : FourEarTerminalContinuation.graph.Colorable 4 := by
  obtain ⟨whole,_⟩ := FourEarTerminalContinuation.reconstruct four_ear_post.some
  exact ⟨whole⟩

theorem five_ear : FiveEarFlexibleContinuation.graph.Colorable 4 := by
  obtain ⟨whole,_⟩ := FiveEarFlexibleContinuation.reconstruct five_ear_post.some
  exact ⟨whole⟩

end
end FourColor.PaidWheelClosure
