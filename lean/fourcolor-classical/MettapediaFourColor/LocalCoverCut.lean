import MettapediaFourColor.LocalMinimumWidth

/-!
# A cut bound for graph covers

Take a shore of a cut in a cover. Mark the base vertices with at least
one, respectively at least two, representatives on this shore. The
two boundaries together cost at most the lifted cut. This is the first
two levels of the discrete coarea inequality.

If the base costs at least three for every proper cut and the lifted
cut costs at most five, a shore missing a fibre projects injectively.
-/
namespace FourColor.Augment.Local.Cover
open SimpleGraph
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {X V : Type} [Fintype X] [Fintype V] {R : X → X → Prop}
  {G : SimpleGraph V} {S : Finset V} {π : V → X}

def border (R : X → X → Prop) (T : Finset X) :=
  Finset.univ.filter fun e : X × X => e.1 ∈ T ∧ e.2 ∉ T ∧ R e.1 e.2

theorem mem_border {T : Finset X} {x y : X} :
    (x,y) ∈ border R T ↔ x ∈ T ∧ y ∉ T ∧ R x y := by simp [border]

def double (π : V → X) (S : Finset V) :=
  Finset.univ.filter fun x => ∃ a ∈ S, ∃ b ∈ S, π a = x ∧ π b = x ∧ a ≠ b

omit [Fintype V] in
theorem mem_double {x : X} :
    x ∈ double π S ↔ ∃ a ∈ S, ∃ b ∈ S, π a = x ∧ π b = x ∧ a ≠ b := by simp [double]

/-- Every base edge lifts to a matching between its fibres. -/
def Lifts (G : SimpleGraph V) (R : X → X → Prop) (π : V → X) :=
  ∀ x y, R x y → ∃ f : V → V, Function.Injective f ∧
    ∀ a, π a = x → π (f a) = y ∧ G.Adj a (f a)

private def pre (π : V → X) (a : V × V) := (π a.1,π a.2)

variable [DecidableEq X]

private theorem local_cost (h : Lifts G R π) (S : Finset V) (x y : X) :
    (if (x,y) ∈ border R (S.image π) then 1 else 0) +
    (if (x,y) ∈ border R (double π S) then 1 else 0) ≤
    ((border G.Adj S).filter fun z => pre π z = (x,y)).card := by
  let T := (border G.Adj S).filter fun z => pre π z = (x,y)
  by_cases r : R x y
  case neg => simp [mem_border,r]
  obtain ⟨f,inj,e⟩ := h x y r
  have far (u : y ∉ S.image π) (a : V) (xa : π a = x) : f a ∉ S :=
    fun m => u (Finset.mem_image.mpr ⟨_,m,(e _ xa).1⟩)
  have pay (a : V) (m : a ∈ S) (xa : π a = x) (t : f a ∉ S) : (a,f a) ∈ T :=
    Finset.mem_filter.mpr ⟨mem_border.mpr ⟨m,t,(e a xa).2⟩,Prod.ext xa (e a xa).1⟩
  split_ifs with a b b
  · have u := (mem_border.mp a).2.1
    obtain ⟨i,p,j,q,xi,xj,n⟩ := mem_double.mp (mem_border.mp b).1
    have le : ({(i,f i),(j,f j)} : Finset (V × V)) ⊆ T := Finset.insert_subset
      (pay _ p xi (far u i xi)) (Finset.singleton_subset_iff.mpr (pay _ q xj (far u j xj)))
    simpa [n] using Finset.card_le_card le
  · obtain ⟨x₁,y₁,_⟩ := mem_border.mp a
    obtain ⟨i,m,hi⟩ := Finset.mem_image.mp x₁
    exact Finset.card_pos.mpr ⟨_,pay _ m hi (far y₁ _ hi)⟩
  · obtain ⟨x₂,y₂,_⟩ := mem_border.mp b
    obtain ⟨i,p,j,q,xi,xj,n⟩ := mem_double.mp x₂
    by_cases w : f i ∈ S
    · have v : f j ∉ S := fun m => y₂ (mem_double.mpr
        ⟨_,w,_,m,(e _ xi).1,(e _ xj).1,fun t => n (inj t)⟩)
      exact Finset.card_pos.mpr ⟨_,pay _ q xj v⟩
    exact Finset.card_pos.mpr ⟨_,pay _ p xi w⟩
  · exact Nat.zero_le _

theorem coarea (h : Lifts G R π) (S : Finset V) :
    (border R (S.image π)).card + (border R (double π S)).card ≤ (border G.Adj S).card := by
  classical
  have u := Finset.sum_le_sum (s := Finset.univ) (fun z (_ : z ∈ (Finset.univ : Finset (X × X))) =>
    local_cost h S z.1 z.2)
  have eq : ∑ j : X × X, ((border G.Adj S).filter (fun i => pre π i = j)).card =
      (border G.Adj S).card := by
    rw [Finset.sum_card_fiberwise_eq_card_filter]
    simp
  rw [← eq]
  simpa only [Prod.eta,Finset.sum_add_distrib,Finset.sum_boole,Finset.filter_mem_eq_inter,
    Finset.univ_inter,Nat.cast_id] using u

def Sharp (R : X → X → Prop) :=
  ∀ T : Finset X, T.Nonempty → Tᶜ.Nonempty → 3 ≤ (border R T).card ∧
    ((border R T).card ≤ 5 → 5 < Tᶜ.card → T.card ≤ 5 ∧ ((border R T).card ≤ 4 → T.card ≤ 2))

theorem descend (h : Lifts G R π) (b : Sharp R)
    (miss : 5 < (S.image π)ᶜ.card) (k : (border G.Adj S).card ≤ 5) :
    S.card ≤ 5 ∧ ((border G.Adj S).card ≤ 4 → S.card ≤ 2) := by
  classical
  by_cases z : S.Nonempty
  case neg => simp [Finset.not_nonempty_iff_eq_empty.mp z]
  have u := coarea h S
  have n := Finset.card_pos.mp (lt_trans (by decide : 0 < 5) miss)
  have a := b _ (z.image _) n
  have one : Set.InjOn π ↑S := by
    intro i p j q e
    by_contra v
    have t : (double π S).Nonempty :=
      ⟨π i,mem_double.mpr ⟨i,p,j,q,rfl,e.symm,v⟩⟩
    have f : double π S ⊆ S.image π := by
      intro x m
      obtain ⟨l,w,_,_,d,_⟩ := mem_double.mp m
      exact Finset.mem_image.mpr ⟨l,w,d⟩
    have := (b _ t (n.mono (Finset.compl_subset_compl.mpr f))).1
    omega
  obtain ⟨s,t⟩ := a.2 (by omega) miss
  rw [Finset.card_image_of_injOn one] at s t
  exact ⟨s,fun v => t (by omega)⟩

end
end FourColor.Augment.Local.Cover
