import MettapediaFourColor.LocalSignTurn

/-!
# The contribution from reversing the order at a vertex
-/
namespace FourColor.Augment.Local.Sign
open SimpleGraph Finset Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24InducedHexCorridorTypes GoertzelV24TwoEdgeCutMinimality
open GoertzelV24BridgelessFaceTwoSided
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (D : Data G) (sph : BridgelessSphericalCubicMapData D.toRotationSystem)
  (g : Geometry G)

def swivel (D : Data G) : Prop := ∀ d, d.snd ≠ (D.vertexRotation d).snd

include sph g in
theorem genuine : swivel D := by
  intro d eq
  have fixed : D.vertexRotation d = d := by
    exact Dart.ext _ _ (Prod.ext (D.vertexRotation_fst d) eq.symm)
  obtain ⟨b,c,hb,_,diff,_⟩ := arms g d.adj
  let e : G.Dart := ⟨(d.fst,b),hb⟩
  have same : D.vertexRotation.SameCycle d e := sph.vertexRotationCyclic d e rfl
  obtain ⟨n,hn⟩ := same.exists_nat_pow_eq
  have stay (n : ℕ) : (D.vertexRotation ^ n) d = d := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ',Equiv.Perm.mul_apply,ih,fixed]
  rw [stay] at hn
  exact diff (congrArg (fun z : G.Dart => z.snd) hn)

variable {D} {x y : V} {f : Sym2 V → Ink}

theorem even : ∀ a b : Ink, a = 0 ∨ b = 0 ∨ a = b → turn b a = turn a b :=
  by decide +kernel

theorem odd : ∀ a b : Ink, a ≠ 0 → b ≠ 0 → a ≠ b → turn b a = turn a b + 2 :=
  by decide +kernel

omit [DecidableEq V] in
include g in
private theorem quiet {i j k : V} (h : Single G x y f) (spot : i = x ∨ i = y)
    (ij : G.Adj i j) (ik : G.Adj i k) :
    turn (f s(i,k)) (f s(i,j)) = turn (f s(i,j)) (f s(i,k)) := by
  have both : ∃ a : Ink, ∀ j, G.Adj i j → f s(i,j) = 0 ∨ f s(i,j) = a := by
    rcases spot with rfl|rfl
    · exact h.ends g
    exact h.swap.ends g
  obtain ⟨a,ok⟩ := both
  apply even
  rcases ok j ij with z|b
  · exact Or.inl z
  exact Or.inr ((ok k ik).imp_right fun l => b.trans l.symm)

omit [DecidableEq V] in
include g in
private theorem regular {i j k : V} (h : Single G x y f) (away : ¬ (i = x ∨ i = y))
    (ij : G.Adj i j) (ik : G.Adj i k) (diff : j ≠ k) :
    turn (f s(i,k)) (f s(i,j)) = turn (f s(i,j)) (f s(i,k)) + 2 := by
  have bright {z : V} (iz : G.Adj i z) : f s(i,z) ≠ 0 := by
    intro hz
    rcases Sym2.eq_iff.mp ((h.zero _ _ iz).mp hz) with e|e
    · exact away (.inl e.1)
    exact away (.inr e.1)
  apply odd _ _ (bright ij) (bright ik)
  intro eq
  obtain ⟨a,aj,ak,all⟩ := last_neighbor g ij ik diff
  have ia := (all a).mpr (.inr (.inl rfl))
  have s := h.sum i a j k ia ij ik aj ak diff
  rw [eq,ink_twice,add_zero] at s
  exact bright ia s

include g in
theorem reverse_at (spin : swivel D) (h : Single G x y f) (d : G.Dart) :
    turn (f (D.vertexRotation d).edge) (f d.edge) =
      turn (f d.edge) (f (D.vertexRotation d).edge) + if d.fst = x ∨ d.fst = y then 0 else 2 := by
  have a := (D.vertexRotation d).adj
  rw [D.vertexRotation_fst] at a
  change turn (f s((D.vertexRotation d).fst,(D.vertexRotation d).snd)) (f s(d.fst,d.snd)) =
    turn (f s(d.fst,d.snd)) (f s((D.vertexRotation d).fst,(D.vertexRotation d).snd)) + _
  rw [D.vertexRotation_fst]
  split
  · rw [add_zero]
    exact quiet g h ‹_› d.adj a
  exact regular g h ‹_› d.adj a (spin d)

end
end FourColor.Augment.Local.Sign
