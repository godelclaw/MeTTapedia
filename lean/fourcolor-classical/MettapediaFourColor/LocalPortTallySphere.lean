import MettapediaFourColor.LocalPortTallyMultiple
import MettapediaFourColor.LocalPortBinaryRecount
import MettapediaFourColor.WheelNeighborhood

/-!
# Supplying the multiplicity law in spherical geometry
-/
namespace FourColor.Augment.Local.Port.Vertex.Tally
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open Port.Dual Binary.Restore
variable {W : Type} {G : SimpleGraph W} {x i j : W} {p q : W → Ink}
  {a b c d e : Ink} {z : Fin 5 → W} {S : Finset (W → Ink)}

variable [Fintype W]

variable [G.LocallyFinite] {R : Data G}

/-- Euler in the form needed for the sum of the six pair budgets. -/
theorem degree_sum (G : SimpleGraph W) [G.LocallyFinite] :
    Nat.card G.Dart = ∑ x, G.degree x := by
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ (α := G.Dart)]
  refine (Finset.card_eq_sum_card_fiberwise (f := fun u : G.Dart => u.fst)
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).trans ?_
  apply Finset.sum_congr rfl
  intro i _
  exact (G.dart_fst_fiber_card_eq_degree i).trans
    (SimpleGraph.degree_instance_independent i _ _).symm

omit [Fintype W] in
theorem rim [Finite W] (geo : WheelGeometricDomain.Data R) (five : G.degree x = 5) :
    ∃ z, Ring G x z := by
  obtain ⟨y,e⟩ := (G.degree_pos_iff_exists_adj x).mp (by omega)
  let d : G.Dart := ⟨(x,y),e⟩
  have k : G.degree d.fst = 5 := five
  refine ⟨WheelNeighborhood.neighbor R d,
    WheelNeighborhood.adjacent R d,?_,fun i h => WheelNeighborhood.covers R d geo.cyclic k h⟩
  intro i
  rw [WheelNeighborhood.rim_adj_iff R d geo.triangular geo.cyclic k (by decide)
    geo.triangle_facial]
  exact .inl rfl

omit [Fintype W] [G.LocallyFinite] in
theorem saturation [Finite W] (h : Ring G x z) (cl : Moment.Closed (holeAt G x) S)
    (no : ∀ p ∈ S, ¬ Vertex.Proper G p) : Locked G x z S := by
  refine ⟨h,cl,?_⟩
  intro p hp a
  by_contra! miss
  have avail : avoid G x p a := by
    intro i e
    obtain ⟨j,rfl⟩ := h.full i e
    exact (miss j).symm
  have v := along cl hp (Moment.isolated (G := G) (I := (· = x)) (u := x) rfl p a)
  exact no _ v ((place (cl.good _ hp) a).mpr avail)

variable (geo : WheelGeometricDomain.Data R) (con : G.Connected)
  (eq : (∑ i, G.degree i) + 12 = 6 * Fintype.card W)
include geo con eq

theorem five_cycle (five : G.degree x = 5) (cl : Moment.Closed (holeAt G x) S)
    (no : ∀ p ∈ S, ¬ Vertex.Proper G p) :
    ∃ z, Law G R x z S := by
  obtain ⟨z,r⟩ := rim geo five
  exact ⟨z,saturation r cl no,geo,con,five,by rw [degree_sum,eq]⟩

theorem opening (five : G.degree x = 5) (cl : Coupled S (holeAt G x))
    (no : ∀ p ∈ S, ¬ Vertex.Proper G p) :
    (1920 : ℤ) ∣ volume S (holeAt G x) := by
  obtain ⟨_,l⟩ := five_cycle geo con eq five cl (fun p h => no p (Binary.Restore.mem.mp h).1)
  have f := multiple l
  unfold volume
  exact_mod_cast f

theorem quantum (five : G.degree x = 5) (cl : Coupled S (holeAt G x))
    (no : ∀ p ∈ S, ¬ Vertex.Proper G p) {k : ℤ}
    (size : volume S (holeAt G x) = 20 * k) :
    96 ∣ k := by
  have h := opening geo con eq five cl no
  omega

variable {y : W}

theorem sealed (a : Touch G x y) (l : Binary.Restore.Sealed G S)
    {k : ℤ} (report : census G S x k) : 96 ∣ k := by
  have cl := l.1 _ ⟨x,y,a,.inl rfl⟩
  have small : away2 G x y ≤ holeAt G x := by rw [away2,swap]; exact sub _ _
  exact quantum geo con eq a.2.1 (cl.smaller small) l.2 (report _ .refl).1

end
end FourColor.Augment.Local.Port.Vertex.Tally
