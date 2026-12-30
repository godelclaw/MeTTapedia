import MettapediaFourColor.LocalPortTallyConstant
import MettapediaFourColor.LocalPortTallyBoundary

/-!
# Independent cycles from hidden complementary components
-/
namespace FourColor.Augment.Local.Port.Vertex.Tally
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

variable {W : Type} {G : SimpleGraph W} {X Y : W → Prop} {x i j : W}
variable [G.LocallyFinite] {R : Data G} {z : W → F2}

variable [Fintype W]


variable {E : Finset G.Dart}

def grad (E : Finset G.Dart) : (W → F2) →ₗ[F2] (↥E → F2) where
  toFun := fun v d => v d.val.fst + v d.val.snd
  map_add' := by
    intro a b; funext i
    simp only [Pi.add_apply]; exact add_add_add_comm _ _ _ _
  map_smul' := by
    intro a b; funext i
    exact (mul_add a _ _).symm

def dual (R : Data G) (E : Finset G.Dart) : (W → F2) →ₗ[F2] (↥E → F2) where
  toFun := fun v d => jump R v d.val
  map_add' := by
    intro a b; funext i
    simp only [jump,Pi.add_apply]; exact add_add_add_comm _ _ _ _
  map_smul' := by
    intro a b; funext i
    exact (mul_add a _ _).symm

omit [Fintype W] [G.LocallyFinite] in
theorem Orient.still (o : Orient G X E) (v : W → F2) (h : grad E v = 0) : Steady G X v := by
  intro i j ij hi hj
  let d : G.Dart := ⟨(i,j),ij⟩
  have a (k : ↥E) : v k.val.fst = v k.val.snd :=
    (show ∀ x y : F2, x+y=0 → x=y by decide) _ _ (congrFun h k)
  rcases o.total d hi hj with e | e
  · exact a ⟨d,e⟩
  exact (a ⟨_,e⟩).symm

theorem Orient.inj (o : Orient G X E) (geo : WheelGeometricDomain.Data R)
    (con : G.Connected) (split : Split x X Y) (s : Sparse G X) :
    Function.Injective ((dual R E).comp (plant G x Y)) := by
  rw [injective_iff_map_eq_zero]
  intro b h
  have t := split.test b (G := G)
  have f (d : G.Dart) (a : X d.fst) (c : X d.snd) : jump R (plant G x Y b) d = 0 := by
    rcases o.total d a c with e | e
    · exact congrFun h ⟨d,e⟩
    rw [← flip _ _ d]
    exact congrFun h ⟨_,e⟩
  have v := vanish geo.triangular s t f geo.cyclic con
    (fun i => lt_of_lt_of_le (by decide : 0 < 5) (geo.minimum_degree i))
    (fun i a => plant_out b (split.apart i a)) split.left (plant_out b split.right)
  apply plant_injective (G := G) (x := x) (X := Y)
  rw [map_zero,v]

/-- Every component cut off from x on the complementary side
uses an independent cycle of the selected side. -/
theorem cycles (o : Orient G X E) (geo : WheelGeometricDomain.Data R) (con : G.Connected)
    (split : Split x X Y) (s : Sparse G X) :
    (vertices X).card + (away G x Y).card ≤ E.card + (pieces G X).card := by
  have b := bound (grad E) (sample G X)
    (fun a b m n => decide_bits a b (o.still _ m) (o.still _ n)) _
    (o.inj geo con split s) (fun u v => by
      have z := orthogonal geo.triangular s o (split.test (G := G) u) v
      rw [← Finset.sum_coe_sort] at z
      exact z)
  simp only [Fintype.card_sum,Fintype.card_coe] at b
  have eq : (vertices X).card + (vertices (fun i => ¬ X i)).card = Fintype.card W := by
    classical
    unfold vertices
    rw [← Finset.card_univ (α := W)]
    convert Finset.card_filter_add_card_filter_not (s := Finset.univ) X using 2
    congr 1; ext; simp
  omega

end
end FourColor.Augment.Local.Port.Vertex.Tally
