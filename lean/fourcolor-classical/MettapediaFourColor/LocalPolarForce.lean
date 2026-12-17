import MettapediaFourColor.LocalPolarStart

/-! # Propagating three matches from a single pole

The other vacancy must have the opposite sign. Each next port
of the same sign as the pole is therefore covered. -/
namespace FourColor.Augment.Local.Polar
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
variable {n : ℕ}

variable {M : SimpleGraph (V n)} {p : V n → F2} {b : Bool}

def Held (M : SimpleGraph (V n)) (x : V n) (i : T) := M.Adj x (port x i)

def Fixed (M : SimpleGraph (V n)) (b : Bool) :=
  Free M (pole n b) ∧ ∀ t, Held M (arm n b t) 1

theorem unique_colour [DecidableRel (graph n).Adj] (g : Geometry (graph n))
    (s : State (graph n) M p) (h : Fixed M b) (k : rank M ≤ 2) :
    ∀ x, x ≠ pole n b → p x = p (pole n b) → ¬Free M x := by
  classical
  have two : rank M = 2 := by
    have d := count (G := graph n) (M := M) ⟨s.sub,s.unique⟩
    have e : Fintype.card (V n) = 6*n + 14 := by
      simp only [V,T,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,
        Fintype.card_option,Fintype.card_fin]
      omega
    have l : 0 < rank M :=
      Finset.card_pos.mpr ⟨pole n b,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.1⟩⟩
    omega
  obtain ⟨v,a⟩ := Finset.card_eq_one.mp (two_sides g s two (p (pole n b))).1
  have key (y) (f : Free M y) (l : p y = p (pole n b)) : y = v :=
    Finset.mem_singleton.mp (a ▸ Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,f⟩,l⟩)
  exact fun x ne t f => ne ((key x f t).trans (key _ h.1 rfl).symm)

theorem apart (s : State (graph n) M p) {x : V n} {j : T} (h : Held M x j)
    {i : T} (d : i ≠ j) : p x ≠ p (port x i) :=
  s.signs (hit _ _) (fun z => d (port_inj x (s.unique z h)))

theorem must {x : V n} (s : State (graph n) M p)
    (a : ¬ Free M x) (h : ¬ Held M x 1) (k : ¬ Held M x 2) : Held M x 0 := by
  obtain ⟨y,e⟩ := not_forall_not.mp a
  obtain ⟨j,rfl⟩ := (show ∃ j, port x j = y from s.sub e)
  fin_cases j
  · exact e
  · exact (h e).elim
  · exact (k e).elim

theorem away (s : State (graph n) M p) {x : V n} {j i : T} (h : Held M x j)
    (d : i ≠ j) : ¬ Held M x i :=
  fun e => d (port_inj x (s.unique e h))

theorem force_pair [DecidableRel (graph n).Adj] (g : Geometry (graph n))
    (s : State (graph n) M p) (h : Fixed M b) (k : rank M ≤ 2)
    {x y : V n} (e : port x 1 = y) (f : port y 1 = x) (ne : y ≠ pole n b)
    (m : Held M x 0) (u : ¬Held M y 2) (d : p (port y 2) ≠ p (pole n b)) :
    Held M y 0 ∧ p x ≠ p (pole n b) := by
  have v := s.signs (hit y 2) u
  have l := apart s m (show (1 : T) ≠ 0 by decide)
  rw [e] at l
  have eq := (show ∀ x y z : F2, x ≠ y → y ≠ z → x = z by decide) _ _ _ v d
  refine ⟨must s (unique_colour g s h k y ne eq) ?_ u,by rwa [← eq]⟩
  intro o
  unfold Held at o
  rw [f] at o
  apply away s m (show (1 : T) ≠ 0 by decide)
  unfold Held
  rwa [e,adj_comm]

end
end FourColor.Augment.Local.Polar
