import MettapediaFourColor.LocalPortRegionStep

/-!
# Connectedness of the simultaneous quotient

Colour each surviving dart by its connected component. This colour
is constant along each region's boundary by the one-region theorem,
and agrees across each retained edge. An original walk now propagates
the colour to any region.
-/
namespace FourColor.Augment.Local.Port.Region
open Equiv Equiv.Perm SimpleGraph
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalOverlap QuotientDartGeometry SingleClusterQuotient
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable


open QuotientExteriorOrbits (component component_node component_edge)
variable {V W : Type} {G : SimpleGraph V} (R : Data G) (tri : Triangular R)
  (q : V → W)

structure Disks (G : SimpleGraph V) (q : V → W) : Prop where
  inside : ∀ c, (G.induce (RegionOf q c)).Connected
  outside : ∀ c, (G.induce (RegionOf q c)ᶜ).Connected

theorem crossing (conn : G.Connected) (reg : Disks G q) (c : W) :
    ∃ v ∈ RegionOf q c, ∃ w ∉ RegionOf q c, G.Adj v w := by
  obtain ⟨v,hv⟩ := Set.nonempty_coe_sort.mp (reg.inside c).nonempty
  exact Wheel.crossing_edge conn hv (Set.nonempty_coe_sort.mp (reg.outside c).nonempty)

theorem onto (conn : G.Connected) (reg : Disks G q) :
    Function.Surjective (fun d : Darts G q => q d.val.fst) := by
  intro c
  obtain ⟨v,hv,w,hw,e⟩ := crossing q conn reg c
  exact ⟨⟨⟨(v,w),e⟩,fun eq => hw (eq.symm.trans hv)⟩,hv⟩

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
  (sph : SphericalSixStarSupply.Sphere G R) (reg : Disks G q)

include sph reg in
theorem uniform (a b : Darts G q) (same : q a.val.fst = q b.val.fst) :
    component R tri q a = component R tri q b := by
  let c := q a.val.fst
  let K := RegionOf q c
  have one_map := SingleClusterCarrier.planar_and_faithful R tri sph K
    (reg.inside c) (reg.outside c) (crossing q sph.connected reg c)
  let ca : Darts G (one q c) := ⟨a.val,sub q c _ a.property⟩
  let cb : Darts G (one q c) := ⟨b.val,sub q c _ b.property⟩
  have path : (carrier R tri (one q c)).CNode ca cb :=
    (one_map.2 ca cb).mpr ((quotient_eq K).mpr (.inr ⟨rfl,same.symm⟩))
  let observe := fun d : Darts G (one q c) =>
    if h : q d.val.fst = c then component R tri q ⟨d.val,survives q d h⟩
    else component R tri q a
  have agree (d : Darts G (one q c)) :
      observe ((carrier R tri (one q c)).node d) = observe d := by
    unfold observe
    by_cases h : q d.val.fst = c
    · rw [dite_eq_left ((single_label R tri q d).mpr h),dite_eq_left h]
      exact (congrArg (component R tri q) (Subtype.ext (step R tri q d h))).trans
        (component_node R tri q _)
    rw [dite_eq_right (mt (single_label R tri q d).mp h),dite_eq_right h]
  have z := congr_of_sameCycle agree path
  unfold observe at z
  rw [dite_eq_left (show q ca.val.fst = c from rfl),
    dite_eq_left (show q cb.val.fst = c from same.symm)] at z
  exact z

include sph reg in
theorem connected (edge : Darts G q) : (carrier R tri q).Connected := by
  have along {u v : V} (p : G.Walk u v) (a b : Darts G q)
      (left : q a.val.fst = q u) (right : q b.val.fst = q v) :
      component R tri q a = component R tri q b := by
    induction p generalizing a with
    | nil => exact uniform R tri q sph reg _ _ (left.trans right.symm)
    | @cons u t v e _ ih =>
      by_cases eq : q u = q t
      · exact ih a (left.trans eq) right
      let d : Darts G q := ⟨⟨(u,t),e⟩,eq⟩
      exact (uniform R tri q sph reg a d left).trans
        ((component_edge R tri q d).symm.trans (ih ((carrier R tri q).edge d) rfl right))
  have all (a b : Darts G q) : component R tri q a = component R tri q b := by
    obtain ⟨p⟩ := sph.connected.preconnected a.val.fst b.val.fst
    exact along p a b rfl rfl
  have unique : Subsingleton (Quotient (carrier R tri q).gcompSetoid) := by
    constructor
    intro x y
    induction x using Quotient.inductionOn with | h a =>
      induction y using Quotient.inductionOn with | h b => exact all a b
  exact Nat.card_eq_one_iff_unique.mpr ⟨unique,⟨component R tri q edge⟩⟩

end
end FourColor.Augment.Local.Port.Region
