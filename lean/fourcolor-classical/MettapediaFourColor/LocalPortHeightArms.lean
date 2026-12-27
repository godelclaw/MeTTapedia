import MettapediaFourColor.LocalPortHeightLoss

/-!
# At least two ports must change together
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {x y i j k l : V} {p q : Sym2 V → Ink} {a : Ink} {d : ℕ} {w : V → ℤ}

theorem even_total (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : Ink) (p q : Sym2 V → Ink) : Even (∑ v, loss G a p q v) := by
  refine ⟨∑ e ∈ G.edgeFinset, difference a p q e,?_⟩
  have t := total (fun _ : V => 1) G a p q
  simp only [one_mul] at t
  rw [t,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  rintro ⟨i,j⟩ hmem
  have e : G.Adj i j := mem_edgeFinset.mp hmem
  simpa only [one_mul,add_mul] using weight (fun _ : V => 1) i j e.ne (difference a p q s(i, j))

def Uniform (G : SimpleGraph V) (x y : V) (a : Ink) (p : Sym2 V → Ink) :=
  ∀ i j, G.Adj i j → (i = x ∨ i = y) → s(i, j) ≠ s(x, y) → p s(i, j) = a

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem uniform (e : EqualArms G x y p a) : Uniform G x y a p := by
  rintro i j h (rfl|rfl) hne
  · exact e.left j h fun k => hne (by rw [k])
  exact e.right j h fun k => hne (by rw [k,Sym2.eq_swap])

theorem at_ends (cubic : ∀ i, G.degree i = 3)
    (o : Opened G x y p) (u : Opened G x y q) (live : a ≠ 0)
    (ends : w x = w y) :
    (∑ v, w v * loss G a p q v) = w x * (∑ v, loss G a p q v) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  by_cases k : v = x
  · rw [k]
  by_cases t : v = y
  · rw [t,ends]
  rw [inner cubic o u live ⟨k,t⟩,mul_zero,mul_zero]

theorem drop (cubic : ∀ i, G.degree i = 3)
    (o : Opened G x y p) (u : Opened G x y q) (live : a ≠ 0)
    (uni : Uniform G x y a p) (t : ¬ Uniform G x y a q) :
    2 ≤ ∑ v, loss G a p q v := by
  have pos (v : V) (e : Sym2 V) (he : e ∈ G.incidenceFinset v)
      (b : v = x ∨ v = y) : 0 ≤ difference a p q e := by
    rw [mem_incidenceFinset] at he
    by_cases h : e = s(x, y)
    · rw [h,difference,(o.zero _ _ o.edge).mpr rfl,(u.zero _ _ o.edge).mpr rfl,sub_self]
    have hit : p e = a := by
      obtain ⟨⟨j,l⟩⟩ := e
      rcases Sym2.mem_iff.mp he.2 with rfl | rfl
      · exact uni _ _ he.1 b h
      change p s(j, v) = a
      change s(j, v) ≠ s(x, y) at h
      rw [Sym2.eq_swap] at h ⊢
      exact uni _ _ (Adj.symm he.1) b h
    simp only [difference,hit,count,ite_true]
    split <;> omega
  have nonneg (v : V) : 0 ≤ loss G a p q v := by
    by_cases b : v = x ∨ v = y
    · exact Finset.sum_nonneg fun e he => pos v e he b
    rw [inner cubic o u live (not_or.mp b)]
  unfold Uniform at t
  push Not at t
  obtain ⟨i,j,ij,b,h,t⟩ := t
  have m : s(i, j) ∈ G.incidenceFinset i := by
    rw [mem_incidenceFinset]; exact ⟨ij,Sym2.mem_mk_left _ _⟩
  have one : 1 ≤ loss G a p q i := by
    have r := Finset.single_le_sum (f := difference a p q) (fun e he => pos i e he b) m
    simpa [difference,uni _ _ ij b h,count,t,loss] using r
  have two := Finset.single_le_sum (f := loss G a p q) (fun v _ => nonneg v)
    (Finset.mem_univ i)
  obtain ⟨z,hz⟩ := even_total G a p q
  omega

end
end FourColor.Augment.Local.Port.Height
