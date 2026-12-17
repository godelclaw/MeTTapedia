import MettapediaFourColor.LocalRouting

/-!
# Completing a partial matching with a prescribed edit region

On a graph of degree two, odd incidence forces degree one. This is
what turns parity routing into honest matching reconstruction. The
editable graph can be disconnected and the exterior can be fixed.
-/
namespace FourColor.Augment.Local.Route
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

variable {V : Type} {T A P K : SimpleGraph V} {w : V → V → F2}

def bit (P : SimpleGraph V) (i j : V) : F2 := if P.Adj i j then 1 else 0

def need (P : SimpleGraph V) (i : V) : F2 := if ∃ j, P.Adj i j then 0 else 1

def fixes (A P K : SimpleGraph V) : Prop :=
  ∀ ⦃i j⦄, ¬A.Adj i j → (K.Adj i j ↔ P.Adj i j)

theorem bit_sym (P : SimpleGraph V) (i j : V) : bit P i j = bit P j i := by
  simp only [bit,adj_comm (u := i) (v := j)]

theorem bit_test (P : SimpleGraph V) (i j : V) : bit P i j ≠ 0 ↔ P.Adj i j := by
  simp [bit]

variable [Fintype V]

theorem bit_sum (p : PairingChange T P) (i : V) :
    ∑ j, bit P i j = 1 + need P i := by
  by_cases h : ∃ j, P.Adj i j
  · obtain ⟨j,e⟩ := h
    have d : need P i = 0 := ite_eq_left ⟨j,e⟩
    rw [d,add_zero,Finset.sum_eq_single j]
    · exact ite_eq_left e
    · exact fun k _ ne => ite_eq_right fun b => ne (p.unique b e)
    simp
  have t : ∀ j, ¬P.Adj i j := not_exists.mp h
  simp [bit,need,t]

theorem full_sum (p : Full T P) (i : V) :
    ∑ j, bit P i j = 1 := by
  rw [bit_sum p.toPairingChange,need,ite_eq_left (p.hit i),add_zero]

theorem difference (p : PairingChange T P) (q : Full T K) (f : fixes A P K) :
    Runs A (bit K + bit P) (need P) := by
  refine ⟨fun i j => congrArg₂ (·+·) (bit_sym K i j) (bit_sym P i j),
    fun i j a => ?_,fun i => ?_⟩
  · simp only [Pi.add_apply,bit,f a,twice]
  simp only [Pi.add_apply,Finset.sum_add_distrib,full_sum q,bit_sum p,← add_assoc,twice,zero_add]

theorem graph_of_odd (d : ∀ i, T.degree i = 2)
    (u : Runs T w (fun _ => 1)) :
    ∃ K, Full T K ∧ ∀ i j, K.Adj i j ↔ w i j ≠ 0 := by
  let K : SimpleGraph V :=
    { Adj := fun i j => w i j ≠ 0
      symm := ⟨fun i j a h => a ((u.sym i j).trans h)⟩
      loopless := ⟨fun i h => h (u.off (fun u => u.ne rfl))⟩ }
  have sub : K ≤ T := fun i j e => Classical.byContradiction fun n => e (u.off n)
  have pick (i : V) : ∃ j, K.Adj i j ∧ ∀ k, K.Adj i k → k = j := by
    obtain ⟨a,b,ab,l⟩ := Finset.card_eq_two.mp
      ((T.card_neighborFinset_eq_degree i).trans (d i))
    have z : w i a + w i b = 1 := by
      have q : ∑ j ∈ T.neighborFinset i, w i j = 1 :=
        (Finset.sum_subset (Finset.subset_univ _) fun j _ h =>
          u.off (fun t => h ((T.mem_neighborFinset _ _).mpr t))).trans (u.sum i)
      simpa [l,ab] using q
    have lim (k) (e : K.Adj i k) : k = a ∨ k = b := by
      have b := (T.mem_neighborFinset _ _).mpr (sub e)
      simpa [l] using b
    have c := (show ∀ x y : F2, x+y = 1 → (x ≠ 0 ∧ y = 0) ∨ (x = 0 ∧ y ≠ 0)
      by decide) _ _ z
    rcases c with ⟨h,n⟩|⟨n,h⟩
    · exact ⟨a,h,fun k e => (lim k e).resolve_right (by rintro rfl; exact e n)⟩
    exact ⟨b,h,fun k e => (lim k e).resolve_left (by rintro rfl; exact e n)⟩
  refine ⟨K,⟨⟨sub,?_⟩,fun i => (pick i).imp fun _ h => h.1⟩,fun _ _ => Iff.rfl⟩
  intro i j k ij ik
  obtain ⟨_,_,a⟩ := pick i
  exact (a j ij).trans (a k ik).symm

theorem repair_iff (d : ∀ i, T.degree i = 2)
    (p : PairingChange T P) (a : A ≤ T) :
    (∃ K, Full T K ∧ fixes A P K) ↔ evenOn A (need P) := by
  refine ⟨fun ⟨_,q,e⟩ => (difference p q e).even,fun h => ?_⟩
  obtain ⟨v,u⟩ := fill h
  have b : Runs T (v + bit P) (fun _ => 1) := by
    refine ⟨fun i j => congrArg₂ (·+·) (u.sym i j) (bit_sym P i j),
      fun i j n => ?_,fun i => ?_⟩
    · simp [bit,u.off (fun z => n (a z)),show ¬P.Adj i j from fun z => n (p.sub z)]
    simp only [Pi.add_apply,Finset.sum_add_distrib,bit_sum p,u.sum,add_left_comm _ (1:F2),
      twice,add_zero]
  obtain ⟨K,r,k⟩ := graph_of_odd d b
  refine ⟨K,r,fun i j e => ?_⟩
  simp only [k,Pi.add_apply,u.off e,zero_add,bit_test]

end
end FourColor.Augment.Local.Route
