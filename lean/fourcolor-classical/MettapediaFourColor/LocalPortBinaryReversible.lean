import MettapediaFourColor.LocalPortBinaryFiberMatch

/-!
# Moving a single vacancy inside the same two-hole Kempe class
-/
namespace FourColor.Augment.Local.Port.Vertex.Binary
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open Port.Dual Dual.Moment RimWord
open Crown (ink)
open Wheel.Parallel.Ternary.ThreeFives.Diameter
open Chamber.Layer Cube
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {r : W → Ink}
  {X Y Z : W → F2} {a b c : Ink} {n : ℕ}

namespace Restore
variable {K G : SimpleGraph W} {S T : Finset (W → Ink)} {z : Fin 6 → W} {w : Word 6}
  {x y t : W} {I : W → Prop}

abbrev Pocket (G : SimpleGraph W) (S : Finset (W → Ink)) (x : W) :=
  ↥(keep (holeAt G x) S)

/-- A lossless transport of all assignments. A common assignment
already works at either vacancy, and is retained literally. -/
structure Passage (G : SimpleGraph W) (S : Finset (W → Ink)) (x y : W) where
  send : Pocket G S x ≃ Pocket G S y
  path : ∀ p, Vertex.Route (away2 G x y) p.val (send p).val
  fixed : ∀ p, Vertex.Proper (holeAt G y) p.val → (send p).val = p.val

theorem Passage.back (e : Passage G S x y) (p : Pocket G S y) :
    Vertex.Route (away2 G x y) p.val (e.send.symm p).val := by
  have g : Vertex.Proper (away2 G x y) (e.send.symm p).val :=
    fun _ _ ij => (mem.mp (e.send.symm p).property).2 ⟨ij.1,ij.2.1,ij.2.2.2.2⟩
  have r := Moment.reverse g (e.path (e.send.symm p))
  rwa [Equiv.apply_symm_apply] at r

theorem Passage.flip (e : Passage G S x y) : Nonempty (Passage G S y x) := by
  refine ⟨e.send.symm,?_,?_⟩
  · intro p
    rw [away2,swap]
    exact e.back p
  intro p h
  let q : Pocket G S x := ⟨p.val,mem.mpr ⟨(mem.mp p.property).1,h⟩⟩
  have t : e.send q = p := Subtype.ext (e.fixed q (mem.mp p.property).2)
  exact congrArg Subtype.val (e.send.symm_apply_eq.mpr t.symm)

theorem orbit_eq (ok : Vertex.Proper H p) (e : Vertex.Route H p q) :
    Vertex.Route H p = Vertex.Route H q := by
  funext r
  exact propext ⟨fun h => (Moment.reverse ok e).trans h,fun h => e.trans h⟩

theorem PairPatch.move [Finite W] (f : PairPatch G x y z) (cl : Moment.Closed (away2 G x y) S)
    (miss : ∀ q ∈ S, ¬ Vertex.Proper G q) : Nonempty (Passage G S x y) := by
  classical
  let key := Vertex.Route (away2 G x y)
  have size (i : (W → Ink) → Prop) :
      ((keep (holeAt G x) S).filter fun p => key p = i).card =
      ((keep (holeAt G y) S).filter fun p => key p = i).card := by
    let T := S.filter fun p => key p = i
    have memT (p) : p ∈ T ↔ p ∈ S ∧ key p = i := Finset.mem_filter
    have ct : Moment.Closed (away2 G x y) T := by
      refine ⟨fun p hp => cl.good _ ((memT p).mp hp).1,?_⟩
      intro p hp q st
      obtain ⟨a,b⟩ := (memT p).mp hp
      exact (memT q).mpr ⟨cl.step p a _ st,(orbit_eq (cl.good p a) (.single st)).symm.trans b⟩
    obtain ⟨u,_,l,r⟩ := f.split ct (fun p hp => miss p ((memT p).mp hp).1)
    have h (K : SimpleGraph W) :
        (keep K S).filter (fun p => key p = i) = keep K T := by
      ext p
      simp only [Finset.mem_filter,mem,memT]
      tauto
    rw [h,h]
    omega
  obtain ⟨e,l,fixed⟩ := match_fix (A := keep (holeAt G x) S)
    (B := keep (holeAt G y) S) key size
  refine ⟨e,?_,fun p hp => fixed p (mem.mpr ⟨(mem.mp p.property).1,hp⟩)⟩
  intro p
  have h : key (e p) (e p) := .refl
  rw [l] at h
  exact h

end Restore

end
end FourColor.Augment.Local.Port.Vertex.Binary
