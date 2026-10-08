import Mettapedia.GraphTheory.FourColor.HexagonalTwoRowGrowthReduction

/-!
# An ordered three-step cut supplies a geometric row

The input names the entire actual boundary of a vertex side. Boundary
vertices on the inside are distinct, and three facial steps join each
boundary dart to the mate of the next. The ring vertices, stars and both
interfaces are constructed from these observations. Cubic rotation and
the complete old boundary exclude all vertex collisions; short output
faces exclude chords.

This is a scoped geometric supply law. It does not assert that every
spherical map contains a side with this boundary pattern.
-/

namespace Mettapedia.GraphTheory.FourColor.ThreeStepCutRow

open GoertzelV24OpenTangleComposition GoertzelV24RotationCutDartDecomposition
open GoertzelV24HexFaceRungType GoertzelV24TwoEdgeCutMinimality
open PhysicalForkCodeFaces ZigzagRing CyclicPortChordExclusion
open Fin.NatCast

noncomputable section
universe u
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V E : Type u} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {RS : RotationSystem.{u,u,u} V E} {k : ℕ} [NeZero k] {inner : V → Prop}

/-- Colour-independent observations on an entire vertex-side boundary. -/
structure Cut (RS : RotationSystem.{u,u,u} V E) (k : ℕ) [NeZero k]
    (inner : V → Prop) where
  order : Fin k ≃ BoundaryDart RS inner
  simple : Function.Injective (fun i => RS.vertOf (order i).1.1)
  three_steps : ∀ i, (RS.phi ^ 3) (order i).1.1 = RS.alpha (order (i + 1)).1.1

namespace Cut

variable (C : Cut RS k inner)

def input (i : Fin k) : RS.D := RS.alpha (C.order i).1.1
def middle (i : Fin k) : RS.D := RS.alpha (RS.rho (C.input i))
def base : Vtx k → RS.D
  | .inl i => C.input i
  | .inr i => C.middle i
def vertex (v : Vtx k) : V := RS.vertOf (C.base v)
def dart (d : AllDart k) : RS.D :=
  (RS.rho ^ (starCoordinates d).2.val) (C.base (starCoordinates d).1)

theorem input_outside (i : Fin k) : ¬ inner (RS.vertOf (C.input i)) := (C.order i).2
theorem input_mate_inside (i : Fin k) : inner (RS.vertOf (RS.alpha (C.input i))) := by
  simpa only [input,RS.alpha_involutive] using (C.order i).1.2

include C in
theorem boundary_vertex_injective :
    Function.Injective (fun b : BoundaryDart RS inner => RS.vertOf b.1.1) := by
  intro a b h
  obtain ⟨i,rfl⟩ := C.order.surjective a
  obtain ⟨j,rfl⟩ := C.order.surjective b
  exact congrArg C.order (C.simple h)

theorem input_injective : Function.Injective C.input := by
  intro i j h
  apply C.order.injective
  apply Subtype.ext
  apply Subtype.ext
  simpa only [input,RS.alpha_involutive] using congrArg RS.alpha h

variable (hC : Cubic3 RS)

include hC

/-- The outside two-edge part of the observed facial arc. -/
theorem second_edge (i : Fin k) :
    RS.alpha (RS.rho (C.middle i)) = RS.rho (RS.rho (C.input (i + 1))) := by
  have h := C.three_steps i
  change RS.rho (RS.alpha (RS.rho (C.middle i))) = C.input (i + 1) at h
  have hh := congrArg (fun d => RS.rho (RS.rho d)) h
  simpa only [hC.cube] using hh

/-- A return to the old side would give two boundary darts at the same
inside vertex, contradicting the observed simple boundary. -/
theorem middle_outside (i : Fin k) : ¬ inner (RS.vertOf (C.middle i)) := by
  intro hi
  let a : BoundaryDart RS inner := ⟨⟨C.middle i,hi⟩, by
    simpa only [middle,RS.alpha_involutive,RS.vert_rho] using C.input_outside i⟩
  let b : BoundaryDart RS inner := ⟨⟨RS.rho (C.middle i),by simpa only [RS.vert_rho] using hi⟩, by
    rw [C.second_edge hC i,RS.vert_rho,RS.vert_rho]
    exact C.input_outside (i + 1)⟩
  have same : a = b := C.boundary_vertex_injective (by
    change RS.vertOf (C.middle i) = RS.vertOf (RS.rho (C.middle i))
    rw [RS.vert_rho])
  exact hC.moves _ (congrArg (fun b : BoundaryDart RS inner => b.1.1) same).symm

theorem input_ne_rotate (i j : Fin k) : C.input i ≠ RS.rho (C.input j) := by
  intro h
  have hm : RS.alpha (C.input i) = C.middle j := congrArg RS.alpha h
  exact C.middle_outside hC j (hm ▸ C.input_mate_inside i)

theorem input_vertex_injective : Function.Injective (fun i => RS.vertOf (C.input i)) := by
  intro i j h
  rcases hC.fiber (C.input i) (C.input j) h.symm with he | he | he
  · exact C.input_injective he.symm
  · exact (C.input_ne_rotate hC j i he).elim
  · have hh := congrArg RS.rho he
    rw [hC.cube] at hh
    exact (C.input_ne_rotate hC i j hh.symm).elim

omit hC in
theorem middle_injective : Function.Injective C.middle := by
  intro i j h
  apply C.input_injective
  apply RS.rho.injective
  simpa only [middle,RS.alpha_involutive] using congrArg RS.alpha h

theorem middle_ne_rotate (i j : Fin k) : C.middle i ≠ RS.rho (C.middle j) := by
  intro h
  have he : RS.rho (C.input i) = RS.rho (RS.rho (C.input (j + 1))) := by
    calc
      RS.rho (C.input i) = RS.alpha (C.middle i) := by
        simp only [middle,RS.alpha_involutive]
      _ = RS.alpha (RS.rho (C.middle j)) := congrArg RS.alpha h
      _ = _ := C.second_edge hC j
  exact C.input_ne_rotate hC i (j + 1) (RS.rho.injective he)

theorem middle_vertex_injective : Function.Injective (fun i => RS.vertOf (C.middle i)) := by
  intro i j h
  rcases hC.fiber (C.middle i) (C.middle j) h.symm with he | he | he
  · exact C.middle_injective he.symm
  · exact (C.middle_ne_rotate hC j i he).elim
  · have hh := congrArg RS.rho he
    rw [hC.cube] at hh
    exact (C.middle_ne_rotate hC i j hh.symm).elim

theorem mixed_slot (i j : Fin k)
    (h : RS.vertOf (C.middle j) = RS.vertOf (C.input i)) :
    C.middle j = RS.rho (C.input i) := by
  rcases hC.fiber (C.input i) (C.middle j) h with he | he | he
  · have outside : ¬ inner (RS.vertOf (RS.alpha (C.middle j))) := by
      simpa only [middle,RS.alpha_involutive,RS.vert_rho] using C.input_outside j
    exact (outside (he ▸ C.input_mate_inside i)).elim
  · exact he
  · have hn := C.second_edge hC j
    rw [he,hC.cube] at hn
    have inside := C.input_mate_inside i
    rw [hn,RS.vert_rho,RS.vert_rho] at inside
    exact (C.input_outside (j + 1) inside).elim

omit hC in
theorem reflection_symm (i j : Fin k) (h : C.middle j = RS.rho (C.input i)) :
    C.middle i = RS.rho (C.input j) := by
  simpa only [middle,RS.alpha_involutive] using (congrArg RS.alpha h).symm

theorem reflection_step (i j : Fin k) (h : C.middle j = RS.rho (C.input i)) :
    C.middle (j - 1) = RS.rho (C.input (i + 1)) := by
  have hs := C.reflection_symm i j h
  have hi := C.second_edge hC i
  rw [hs] at hi
  have hj := congrArg RS.alpha (C.second_edge hC (j - 1))
  simp only [RS.alpha_involutive,sub_add_cancel] at hj
  exact RS.rho.injective (hj.trans hi)

/-- A mixed collision propagates by reflection until an edge would equal
its mate. This argument is uniform in the boundary length. -/
theorem reflection_impossible (i j : Fin k) : C.middle j ≠ RS.rho (C.input i) := by
  have hn : ∀ n : ℕ, ∀ a : Fin k, C.middle (a + (↑n : Fin k)) ≠ RS.rho (C.input a) := by
    intro n
    induction n using Nat.twoStepInduction with
    | zero =>
      intro a h
      simp only [Nat.cast_zero,add_zero] at h
      exact RS.alpha_fixfree (RS.rho (C.input a)) h
    | one =>
      intro a h
      simp only [Nat.cast_one] at h
      have hs := C.reflection_symm a (a + 1) h
      have he := C.second_edge hC a
      rw [hs] at he
      exact RS.alpha_fixfree (RS.rho (RS.rho (C.input (a + 1)))) he
    | more n ih _ =>
      intro a h
      have hs := C.reflection_step hC a (a + (↑(n + 2) : Fin k)) h
      apply ih (a + 1)
      have htwo : (2 : Fin k) - 1 = 1 := by rw [← one_add_one_eq_two,add_sub_cancel_right]
      convert hs using 1
      simp [Nat.cast_add,add_sub_assoc,add_comm,add_left_comm,htwo]
  simpa only [Fin.cast_val_eq_self,add_sub_cancel] using hn (j - i).val i

theorem vertex_injective : Function.Injective C.vertex := by
  intro v w h
  cases v with
  | inl i =>
    cases w with
    | inl j => exact congrArg Sum.inl (C.input_vertex_injective hC h)
    | inr j => exact (C.reflection_impossible hC i j (C.mixed_slot hC i j h.symm)).elim
  | inr i =>
    cases w with
    | inl j => exact (C.reflection_impossible hC j i (C.mixed_slot hC j i h)).elim
    | inr j => exact congrArg Sum.inr (C.middle_vertex_injective hC h)

theorem vertex_outside (v : Vtx k) : ¬ inner (C.vertex v) := by
  cases v with
  | inl i => exact C.input_outside i
  | inr i => exact C.middle_outside hC i

omit hC in
theorem dart_vertex (d : AllDart k) : RS.vertOf (C.dart d) = C.vertex ((ring k).vertOf d) := by
  rw [dart,vertOf_rho_pow,vertex,starCoordinates_vertex]

private theorem star_injective (d : RS.D) :
    Function.Injective (fun j : Fin 3 => (RS.rho ^ j.val) d) := by
  have h10 := hC.moves d
  have h21 := hC.moves (RS.rho d)
  have h20 : RS.rho (RS.rho d) ≠ d := by
    intro h
    have hh := congrArg RS.rho h
    rw [hC.cube] at hh
    exact h10 hh.symm
  intro i j h
  fin_cases i <;> fin_cases j <;>
    norm_num only [pow_succ,pow_zero,Equiv.Perm.mul_apply,Equiv.Perm.one_apply] at h <;>
    first | rfl | exact (h10 h).elim | exact (h10 h.symm).elim |
      exact (h21 h).elim | exact (h21 h.symm).elim | exact (h20 h).elim | exact (h20 h.symm).elim

theorem dart_injective : Function.Injective C.dart := by
  intro a b h
  have hv := C.vertex_injective hC ((C.dart_vertex a).symm.trans
    ((congrArg RS.vertOf h).trans (C.dart_vertex b)))
  apply starCoordinates.injective
  apply Prod.ext
  · simpa only [starCoordinates_vertex] using hv
  · apply star_injective hC (C.base (starCoordinates b).1)
    simpa only [dart,starCoordinates_vertex,hv] using h

theorem dart_rotation (d : AllDart k) : RS.rho (C.dart d) = C.dart (rho k d) := by
  rcases d with (⟨i,_ | _⟩ | ⟨i,_ | _⟩) | (i | i) <;>
    simp [dart,starCoordinates,rho,rhoFun,pow_succ,Equiv.Perm.mul_apply,sub_add_cancel,hC.cube]

theorem dart_fiber (d : RS.D) (hd : ∃ v, RS.vertOf d = C.vertex v) :
    ∃ x, C.dart x = d := by
  obtain ⟨v,hv⟩ := hd
  rcases hC.fiber (C.base v) d hv with h | h | h
  · exact ⟨starCoordinates.symm (v,0),by simp [dart,h]⟩
  · exact ⟨starCoordinates.symm (v,1),by simp [dart,h]⟩
  · exact ⟨starCoordinates.symm (v,2),by simp [dart,h,pow_succ,Equiv.Perm.mul_apply]⟩

theorem dart_alpha (d : Dart k) : RS.alpha (C.dart (.inl d)) = C.dart (.inl (flip k d)) := by
  rcases d with ⟨i,_ | _⟩ | ⟨i,_ | _⟩
  · rfl
  · exact RS.alpha_involutive _
  · exact C.second_edge hC i
  · have h := congrArg RS.alpha (C.second_edge hC i)
    simpa [dart,starCoordinates,base,ZigzagRing.flip,pow_succ,Equiv.Perm.mul_apply,
      RS.alpha_involutive] using h.symm

def outputArcs : Arcs RS.phi RS.alpha k where
  port i := C.dart (.inr (.inr (-i)))
  first i := C.dart (.inl (.inl (-i,true)))
  second i := C.dart (.inl (.inr (-i - 1,true)))
  start i := by rw [RotationSystem.phi_apply,RS.alpha_involutive,C.dart_rotation hC]; rfl
  middle i := by rw [RotationSystem.phi_apply,C.dart_alpha hC,C.dart_rotation hC]; rfl
  finish i := by
    rw [RotationSystem.phi_apply,C.dart_alpha hC,C.dart_rotation hC]
    change C.dart (.inr (.inr (-i - 1))) = C.dart (.inr (.inr (-(i + 1))))
    simp [sub_eq_add_neg,add_comm]
  disjoint i j := by intro he; cases C.dart_injective hC he

variable (short : ∀ d : RS.D, (RS.faceOrbit d).card = 5 ∨ (RS.faceOrbit d).card = 6)

include short in
theorem output_no_chord (i j : Fin k) :
    RS.alpha (C.dart (.inr (.inr i))) ≠ C.dart (.inr (.inr j)) := by
  let A := C.outputArcs hC
  have hn := A.no_chord RS.alpha_involutive RS.alpha_fixfree (fun a => by
    have hp := (faceOrbit_isCycleOn RS (A.port a)).pow_card_apply
      (RS.mem_faceOrbit_self (A.port a))
    rcases short (A.port a) with h | h
    · exact Or.inl (h ▸ hp)
    · exact Or.inr (h ▸ hp)) (fun a h => by
    have hdvd := (faceOrbit_isCycleOn RS (A.port a)).pow_apply_eq
      (RS.mem_faceOrbit_self (A.port a)) |>.mp h
    rcases short (A.port a) with he | he <;> norm_num [he] at hdvd) (-i) (-j)
  simpa only [A,outputArcs,neg_neg] using hn

theorem output_outside (i : Fin k) :
    ¬ inner (RS.vertOf (RS.alpha (C.dart (.inr (.inr i))))) := by
  intro hi
  let b : BoundaryDart RS inner := ⟨⟨RS.alpha (C.dart (.inr (.inr i))),hi⟩,by
    rw [RS.alpha_involutive,C.dart_vertex]
    exact C.vertex_outside hC _⟩
  obtain ⟨j,hj⟩ := C.order.surjective b
  have he : C.dart (.inr (.inl j)) = C.dart (.inr (.inr i)) := by
    change C.input j = _
    have hh := congrArg RS.alpha (congrArg (fun b : BoundaryDart RS inner => b.1.1) hj)
    simpa only [input,b,RS.alpha_involutive] using hh
  cases C.dart_injective hC he

include short in
theorem output_off_row (i : Fin k) (v : Vtx k) :
    RS.vertOf (RS.alpha (C.dart (.inr (.inr i)))) ≠ C.vertex v := by
  intro he
  obtain ⟨d,hd⟩ := C.dart_fiber hC _ ⟨v,he⟩
  have hm := congrArg RS.alpha hd
  rw [RS.alpha_involutive] at hm
  cases d with
  | inl d =>
    rw [C.dart_alpha hC] at hm
    cases C.dart_injective hC hm
  | inr p =>
    cases p with
    | inl j =>
      have inside : inner (RS.vertOf (RS.alpha (C.dart (.inr (.inl j))))) := C.input_mate_inside j
      rw [hm,C.dart_vertex] at inside
      exact C.vertex_outside hC _ inside
    | inr j => exact C.output_no_chord hC short i j hd.symm

/-- All incidence, orientation, freshness and complete boundary guards are
outputs of the geometric cut observations. No colouring is an input. -/
def row : TubeSlab.ZigzagSlab RS k inner where
  ι := C.dart
  vtx := C.vertex
  ι_inj := C.dart_injective hC
  vtx_inj := C.vertex_injective hC
  vtx_not_inner := C.vertex_outside hC
  vert_ι := C.dart_vertex
  alpha_interior := C.dart_alpha hC
  in_inner := C.input_mate_inside
  out_not_inner := C.output_outside hC
  out_not_slab := C.output_off_row hC short
  cubic_slab := C.dart_fiber hC
  boundary_inner b := by
    obtain ⟨i,hi⟩ := C.order.surjective b
    refine ⟨i,?_⟩
    change b.1.1 = RS.alpha (C.input i)
    simpa only [input,RS.alpha_involutive] using
      (congrArg (fun b : BoundaryDart RS inner => b.1.1) hi).symm

theorem row_rotation : (C.row hC short).RotationCompatible := C.dart_rotation hC

/-- The supplied boundary coordinates are retained literally. -/
theorem row_input : (C.row hC short).inEquiv = C.order := by
  ext i
  apply Subtype.ext
  apply Subtype.ext
  exact RS.alpha_involutive (C.order i).1.1

end Cut
end
end Mettapedia.GraphTheory.FourColor.ThreeStepCutRow
