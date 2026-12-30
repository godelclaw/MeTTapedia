import MettapediaFourColor.HexTurnIntegration

/-!
# Both outside triples can be made nonmonochromatic
-/
namespace FourColor.HexTurn.Net
open SimpleGraph Finset Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

variable {I A B : Type} {a : I → Fin 3 → A} {b : I → Fin 3 → B}
  {flip : Side I → Side I}

def value (k : Cell I → Fin 3) (e : Marks I) : F2 :=
  active k ((e.1,none),e.2)

theorem split (k : Cell I → Fin 3) (sel : ∀ t, active k (join flip t) = active k t)
    (i : I) (r : Fin 3) :
    value k (i,r) = active k (outer (i,r,false)) + active k (outer (i,r,true)) := by
  have eq := active_sum k (i,some r)
  have st : active k ((i,some r),0) = value k (i,r) := sel ((i,none),r)
  rw [st] at eq
  exact (by decide : ∀ u v w : F2, u+v+w = 0 → u = v+w) _ _ _ eq

variable [Fintype I]

theorem Pulse.even (h : Pulse b a flip) (k : Cell I → Fin 3)
    (sel : ∀ t, active k (join flip t) = active k t)
    (y : I ⊕ B → F2) : value k ⬝ᵥ incidence b y = 0 := by
  let f (e : Side I) := active k (outer e) * y (.inr (edge b a e).1)
  have row (i : I) :
      ∑ r, value k (i,r) * incidence b y (i,r) = ∑ t, f (i,t) := by
    have z : ∑ r, value k (i,r) = 0 := by
      rw [Fin.sum_univ_three]
      exact active_sum k (i,none)
    change ∑ r, value k (i,r) * (y (.inl i) + y (.inr (b i r))) = _
    simp_rw [mul_add]
    rw [sum_add_distrib,← sum_mul,z,zero_mul,zero_add,Fintype.sum_prod_type]
    apply sum_congr rfl
    intro r _
    rw [split k sel,add_mul,Fintype.sum_bool,add_comm]
    rfl
  rw [dotProduct,Fintype.sum_prod_type]
  simp_rw [row]
  rw [← Fintype.sum_prod_type f]
  apply sum_involution (fun e _ => flip e)
  · intro e _
    have c := sel (outer e)
    rw [join_outer] at c
    unfold f
    rw [c,(h e).2.2,zmod2_add_self]
  · exact fun _ _ _ => (h _).2.1
  · exact fun _ _ => mem_univ _
  · exact fun _ _ => (h _).1

variable [Fintype A] [Fintype B]

/-- Every triple on one side varies in the same assignment, with
no upper bound on the number of triples using a particular site. -/
theorem Sheet.shade (s : Sheet a b) (paired : Paired b a)
    (dist : ∀ i, Function.Injective (a i)) :
    ∃ x : A → F2, ∀ i, ∃ t, eval a x i t = 1 := by
  obtain ⟨f,p⟩ := paired
  have h : Pulse b a f := p
  obtain ⟨k,sel⟩ := h.pick dist
  obtain ⟨x,eq⟩ := s.lift (value k) (h.even k sel)
  refine ⟨x,fun i => ?_⟩
  let r := step (k (i,none))
  have ne : k (i,none) ≠ r := (by decide : ∀ j, j ≠ step j) _
  exact ⟨step r,(congrFun eq (i,r)).trans (ite_eq_right ne)⟩

end
end FourColor.HexTurn.Net
