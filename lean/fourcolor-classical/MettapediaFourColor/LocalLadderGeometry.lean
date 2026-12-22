import MettapediaFourColor.LocalLadderBlank

/-! A short cycle in a cubic ladder would give a small cut with both sides large. -/
namespace FourColor.Augment.Local.Ladder
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
variable {k : ℕ}

instance (k : ℕ) : DecidableRel (graph k).Adj := fun _ _ => Classical.propDecidable _

theorem cubic (k : ℕ) (v : V k) : (graph k).degree v = 3 := by
  have e : (graph k).neighborFinset v = Finset.univ.image (port v) := by
    ext x
    rw [mem_neighborFinset]
    change (∃ i, port v i = x) ↔ _
    simp
  rw [← card_neighborFinset_eq_degree,e,Finset.card_image_of_injective _ (port_inj v)]
  exact Fintype.card_fin 3

theorem connected (k : ℕ) : (graph k).Connected := by
  classical
  have : Nonempty (V k) := ⟨foot false false (first k)⟩
  constructor
  intro u v
  by_contra neg
  let S := Finset.univ.filter ((graph k).Reachable u)
  have cut : Border S ∅ := by
    intro x y e
    left
    simp only [S,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨fun h => h.trans e.reachable,fun h => h.trans e.symm.reachable⟩
  have large {A : Finset (V k)} {x : V k} (p : Border A ∅) (h : x ∈ A)
      {i : ℕ} (f : i ≤ Ladder.h k) (m : Blank A false i) : False :=
    (Finset.card_pos.mpr ⟨x,h⟩).ne' ((p.bound f m (by simp)).2.2 (by simp))
  obtain ⟨i,f,b|b⟩ := cut.blank (by simp)
  · exact large cut (Finset.mem_filter.mpr ⟨Finset.mem_univ _,.rfl⟩) f b
  exact large cut.flip (x := v) (by simp [S,neg]) f b

theorem large (k : ℕ) : 20 ≤ Fintype.card (V k) := by
  have b := wide k
  have r : 2*m k ≤ (h k+1)*(2*m k) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  simp only [V,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,
    Row,I,X,Y]
  omega

attribute [local instance] Classical.propDecidable

/-- Two neighbours inside a cycle leave at most one edge going out. -/
private theorem short (S : Finset (V k)) (lo : 3 ≤ S.card) (hi : S.card ≤ 4)
    (two : ∀ x ∈ S, ∃ y ∈ S, ∃ z ∈ S,
      (graph k).Adj x y ∧ (graph k).Adj x z ∧ y ≠ z) : False := by
  let out (x y : V k) := (graph k).Adj x y ∧ y ∉ S
  let f (x : V k) := if h : ∃ y, out x y then h.choose else x
  have edge {x y : V k} (a : x ∈ S) (e : (graph k).Adj x y) (n : y ∉ S) : f x = y := by
    obtain ⟨u,i,v,j,⟨r,rfl⟩,⟨s,rfl⟩,d⟩ := two x a
    have o : out x (f x) := by
      have ex : ∃ y, out x y := ⟨y,e,n⟩
      unfold f
      split
      · exact ex.choose_spec
      · contradiction
    have m := o.2
    generalize f x = w at *
    obtain ⟨t,rfl⟩ := o.1
    obtain ⟨l,rfl⟩ := e
    have three : ∀ r s t l : T, r ≠ s → r ≠ t → s ≠ t → r ≠ l → s ≠ l → t = l := by
      decide +kernel
    exact congrArg (port x) (three r s t l (fun h => d (h ▸ rfl))
      (fun h => m (h ▸ i)) (fun h => m (h ▸ j)) (fun h => n (h ▸ i)) (fun h => n (h ▸ j)))
  let C := S.image fun x => s(x,f x)
  have cut : Border S C := by
    intro x y e
    by_cases a : x ∈ S <;> by_cases b : y ∈ S
    · exact .inl (iff_of_true a b)
    · exact .inr (Finset.mem_image.mpr ⟨x,a,by rw [edge a e b]⟩)
    · exact .inr (Finset.mem_image.mpr ⟨y,b,by rw [edge b e.symm a,Sym2.eq_swap]⟩)
    exact .inl (iff_of_false a b)
  have m : C.card ≤ 4 := Finset.card_image_le.trans hi
  have n : C.card ≤ 5 := by omega
  obtain ⟨i,f,t|t⟩ := cut.blank n
  · have := (cut.bound f t n).2.1 m
    omega
  have h := (cut.flip.bound f t n).2.1 m
  rw [Finset.card_compl] at h
  have := large k
  omega

theorem geometry (k : ℕ) : Geometry (graph k) := by
  refine ⟨cubic k,?_,?_,connected k,lt_of_lt_of_le (by decide : 10 < 20) (large k)⟩
  · intro a b d ab bd da
    apply short ({a,b,d} : Finset (V k))
    · simp [ab.ne,bd.ne,da.ne.symm]
    · simp [ab.ne,bd.ne,da.ne.symm]
    simp only [Finset.mem_insert,Finset.mem_singleton]
    rintro x (rfl|rfl|rfl)
    · exact ⟨b,by simp,d,by simp,ab,da.symm,bd.ne⟩
    · exact ⟨a,by simp,d,by simp,ab.symm,bd,da.ne.symm⟩
    exact ⟨a,by simp,b,by simp,da,bd.symm,ab.ne⟩
  intro a b d e ab bd de ea ad
  by_contra be
  apply short ({a,b,d,e} : Finset (V k))
  · simp [ab.ne,bd.ne,de.ne,ea.ne.symm,ad,be]
  · simp [ab.ne,bd.ne,de.ne,ea.ne.symm,ad,be]
  simp only [Finset.mem_insert,Finset.mem_singleton]
  rintro x (rfl|rfl|rfl|rfl)
  · exact ⟨b,by simp,e,by simp,ab,ea.symm,be⟩
  · exact ⟨a,by simp,d,by simp,ab.symm,bd,ad⟩
  · exact ⟨b,by simp,e,by simp,bd.symm,de,be⟩
  exact ⟨a,by simp,d,by simp,ea,de.symm,ad⟩

end
end FourColor.Augment.Local.Ladder
