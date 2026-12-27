import MettapediaFourColor.LocalPortLabelField

/-!
# Disk contraction supplying all the labels at once

Give every pin two neighbours outside the set of pins and contract
it to the first. The edge to the second survives. Which endpoint
comes first is immaterial, even when many pins share endpoints.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Islands.Sides
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Ring
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open LowFaces EndPiece
variable {V U : Type} {G : SimpleGraph V} {H A : V → Prop}
  {l r : V → V} {p : V → Ink} {i j k : V} {a b c : U}
open SimpleGraphDartRotation

structure Spans (G : SimpleGraph V) (H : V → Prop) (l r : V → V) : Prop where
  left : ∀ i, H i → ¬ H (l i)
  right : ∀ i, H i → ¬ H (r i)
  towards : ∀ i, H i → G.Adj (l i) i
  across : ∀ i, H i → G.Adj i (r i)
  different : ∀ i, H i → l i ≠ r i

def block (H : V → Prop) (l : V → V) (j : {j // ¬ H j}) : Set V :=
  {i | i = j.val ∨ H i ∧ l i = j.val}

theorem unique {x y : {j // ¬ H j}} (a : i ∈ block H l x) (b : i ∈ block H l y) :
    x = y := by
  apply Subtype.ext
  by_cases u : H i
  · have off (v : {j // ¬ H j}) : i ≠ v.val := fun e => v.property (e ▸ u)
    exact (a.resolve_left (off x)).2.symm.trans (b.resolve_left (off y)).2
  exact (a.resolve_right (fun k => u k.1)).symm.trans (b.resolve_right (fun k => u k.1))

theorem Spans.patch (s : Spans G H l r) (x : {j // ¬ H j}) :
    Region.Patch G x.val (block H l x) := by
  have within (i) (m : i ∈ block H l x) : i ∈ Wheel.core G x.val := by
    rcases m with e|⟨u,v⟩
    · exact .inl e
    exact .inr (v ▸ s.towards i u)
  exact ⟨.inl rfl,fun _ m no => (no (within _ m)).elim,fun _ m no => (no (within _ m)).elim⟩

theorem Spans.read (s : Spans G H l r)
    (paint : Region.Paints G (block H l) p) : Reads H l r p := by
  intro i hi
  let x : {j // ¬ H j} := ⟨l i,s.left i hi⟩
  have one : i ∈ block H l x := .inr ⟨hi,rfl⟩
  rw [paint.same x _ (.inl rfl) _ one]
  apply paint.diff (s.across i hi)
  intro j u v
  obtain rfl := unique u one
  exact s.different i hi (v.resolve_right (fun m => s.right i hi m.1)).symm

variable [Finite V] [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) (con : G.Connected)

include geo con in
theorem Spans.disks (s : Spans G H l r) : Region.Regions G (block H l) :=
  ⟨fun _ _ _ a b => unique a b,fun j => (s.patch j).connected,
    fun j => (s.patch j).complement geo con⟩

include geo con in
theorem Spans.reduce (s : Spans G H l r) (hi : H i)
    (small : Region.Supply G) : ∃ p, Reads H l r p := by
  obtain ⟨p,q⟩ := Region.family (s.disks geo con) geo con
    ⟨(l i,i),s.towards i hi⟩ (i := ⟨l i,s.left i hi⟩)
    (.inl rfl) (.inr ⟨hi,rfl⟩) small
  exact ⟨p,s.read q⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Islands.Sides
