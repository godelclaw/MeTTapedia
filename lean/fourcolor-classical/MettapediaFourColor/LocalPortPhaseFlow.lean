import MettapediaFourColor.LocalPortPhaseForest

/-!
# Joining all the requests in each free component

Each request at a vertex sends its value to a common vertex of its
component. Edges may be reused. Addition in the Klein group cancels
duplicate crossings, and zero total demand cancels the last endpoint.
Conversely no flow can transfer a nonzero total between components.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Phase
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open GoertzelV24TwoDefectParity
variable {V : Type} {K F : SimpleGraph V} {f : Sym2 V → Ink} {r : V → Ink}

def Runs (F : SimpleGraph V) (f : Sym2 V → Ink) :=
  ∀ ⦃i j⦄, ¬ F.Adj i j → f s(i, j) = 0

def base (F : SimpleGraph V) (i : V) : V :=
  Classical.choose (show ∃ j, F.Reachable i j from ⟨i,.refl _⟩)

theorem to_base (F : SimpleGraph V) (i : V) : F.Reachable i (base F i) :=
  Classical.choose_spec (show ∃ j, F.Reachable i j from ⟨i,.refl _⟩)

theorem same_base {i j : V} (e : F.Reachable i j) : base F i = base F j := by
  have eq : F.Reachable i = F.Reachable j :=
    funext fun _ => propext ⟨e.symm.trans,e.trans⟩
  unfold base
  congr 1

variable [Fintype V]

def Balanced (F : SimpleGraph V) (r : V → Ink) :=
  ∀ i, (∑ j, if F.Reachable i j then r j else 0) = 0

theorem at_base (h : Balanced F r) (v : V) : (∑ i, pin (base F i) (r i) v) = 0 := by
  by_cases fixed : base F v = v
  · have eq (i : V) : v = base F i ↔ F.Reachable v i := by
      constructor
      · intro same
        rw [same]
        exact (to_base F i).symm
      exact fun a => fixed.symm.trans (same_base a)
    simpa only [pin,eq] using h v
  apply Finset.sum_eq_zero
  intro i _
  exact ite_eq_right (show v ≠ base F i from fun e =>
    fixed ((same_base ((show F.Reachable v i by rw [e]; exact (to_base F i).symm))).trans e.symm))

variable [DecidableRel K.Adj]

def Bit (a w : Ink) := w = 0 ∨ w = a

theorem Bit.add {a u v : Ink} (hu : Bit a u) (hv : Bit a v) : Bit a (u + v) := by
  rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> simp [Bit]

theorem route_bits (g : Geometry K) (sub : F ≤ K) (h : Balanced F r) :
    ∃ f, Boundary K f r ∧ Runs F f ∧
      ∀ a, (∀ i, Bit a (r i)) → ∀ i j, Bit a (f s(i, j)) := by
  choose t ht using fun i => thread_of_reachable g sub (r i) (to_base F i)
  refine ⟨fun e => ∑ i, t i e,?_,?_,?_⟩
  · intro v j k l vj vk vl jk jl kl
    simp only [← Finset.sum_add_distrib]
    simp_rw [fun i => (ht i).ends v j k l vj vk vl jk jl kl,Pi.add_apply]
    rw [Finset.sum_add_distrib,at_base h,add_zero]
    simp [pin]
  · intro i j no
    apply Finset.sum_eq_zero
    intro x _
    exact ((ht x).support i j).resolve_right (fun k => no k.2.1)
  intro a small i j
  apply Finset.sum_induction _ (Bit a) (fun _ _ => Bit.add) (.inl rfl)
  intro x _
  rcases (ht x).support i j with zero|⟨eq,_⟩
  · exact .inl zero
  rw [eq]
  exact small x

theorem route (g : Geometry K) (sub : F ≤ K) (h : Balanced F r) :
    ∃ f, Boundary K f r ∧ Runs F f := by
  obtain ⟨f,b,t,_⟩ := route_bits g sub h
  exact ⟨f,b,t⟩

theorem three_at (g : Geometry K) (i : V) :
    ∃ j k l, K.Adj i j ∧ K.Adj i k ∧ K.Adj i l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l := by
  classical
  obtain ⟨j,l,m,jl,jm,lm,t⟩ := Finset.card_eq_three.mp
    ((K.card_neighborFinset_eq_degree i).trans
      ((degree_instance_independent i _ _).trans (g.cubic i)))
  have mem (w) : K.Adj i w ↔ w ∈ ({j,l,m} : Finset V) := by rw [← mem_neighborFinset,t]
  exact ⟨j,l,m,(mem j).mpr (by simp),(mem l).mpr (by simp),(mem m).mpr (by simp),jl,jm,lm⟩

theorem amount_eq [DecidableEq V] (g : Geometry K) (b : Boundary K f r) :
    amount K f = r := by
  funext i
  obtain ⟨j,l,m,a,c,d,jl,jm,lm⟩ := three_at g i
  rw [amount_at g a c d jl jm lm,b i _ _ _ a c d jl jm lm]

theorem total (g : Geometry K) (b : Boundary K f r) : (∑ i, r i) = 0 := by
  classical
  rw [← amount_eq g b]
  exact sum_vertexKirchhoffSum_eq_zero (G := K) (fun e => f e.val)

theorem balance (g : Geometry K) (b : Boundary K f r) (t : Runs F f) : Balanced F r := by
  intro x
  let R (i) := F.Reachable x i
  let k := Sym2.lift ⟨fun i j => if R i ∧ R j then f s(i, j) else 0,
    fun i j => by
      dsimp only
      rw [Sym2.eq_swap]
      by_cases h : R i <;> simp [h]⟩
  have eq (i j) : k s(i, j) = if R i then f s(i, j) else 0 := by
    change (if R i ∧ R j then f s(i, j) else 0) = _
    by_cases h : R i
    · by_cases d : F.Adj i j
      · have u : R j := h.trans d.reachable
        simp [h,u]
      simp [t d]
    simp [h]
  apply total (f := k) g
  intro i j l m a c d jl jm lm
  rw [eq,eq,eq]
  by_cases w : F.Reachable x i <;> simp [R,w,b i j l m a c d jl jm lm]

theorem route_iff (g : Geometry K) (sub : F ≤ K) :
    (∃ f, Boundary K f r ∧ Runs F f) ↔ Balanced F r :=
  ⟨fun ⟨_,b,t⟩ => balance g b t,route g sub⟩

/-- Only links outside the free graph have prescribed differences. -/
def Agrees (K F : SimpleGraph V) (f l : Sym2 V → Ink) :=
  ∀ ⦃i j⦄, K.Adj i j → ¬ F.Adj i j → l s(i, j) = f s(i, j)

theorem completion (g : Geometry K) (sub : F ≤ K) (b : Boundary K f r) :
    (∃ l, Boundary K l 0 ∧ Agrees K F f l) ↔ Balanced F r := by
  constructor
  · rintro ⟨l,c,w⟩
    let h := fun e => if e ∈ F.edgeSet then (f+l) e else 0
    have eq {i j} (e : K.Adj i j) : h s(i, j) = (f+l) s(i, j) := by
      unfold h
      split
      · rfl
      next ne => simp only [Pi.add_apply,w e ne,ink_twice]
    apply balance (f := h) g
    · intro i j k l a d e jk jl kl
      rw [eq a,eq d,eq e,b.add c i j k l a d e jk jl kl,add_zero]
    exact fun _ _ n => ite_eq_right n
  intro h
  obtain ⟨k,c,w⟩ := route g sub h
  have zero : r + r = 0 := funext fun _ => ink_twice _
  refine ⟨f+k,by simpa only [zero] using b.add c,?_⟩
  exact fun _ _ _ n => (congrArg (_ + ·) (w n)).trans (add_zero _)

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase
