import MettapediaFourColor.LocalPolarOpening

/-! Uniform bounds around each pole -/
namespace FourColor.Augment.Local.Polar
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
variable {n : ℕ}

def throat (n : ℕ) (b : Bool) : Finset (V n) :=
  insert (row n b 3 (false,2)) ((Finset.univ.image fun x : Option T => Sum.inl (b,x)) ∪
    (Finset.univ.image fun y : Fin 3 × Slot => row n b y.1 y.2))

theorem throat_size (n : ℕ) (b : Bool) : (throat n b).card ≤ 25 := by
  unfold throat
  refine (Finset.card_insert_le _ _).trans ?_
  have e := (Finset.card_union_le
    (Finset.univ.image fun x : Option T => (Sum.inl (b,x) : V n))
    (Finset.univ.image fun y : Fin 3 × Slot => row n b y.1 y.2)).trans
    (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
  apply (Nat.add_le_add_right e 1).trans
  simp [Slot,T]

theorem near_pole (g : 12 ≤ n) (b : Bool) (x : V n) (h : level b x ≤ n + 2) :
    (graph n).dist (pole n b) x ≤ level b x := by
  by_cases a : level b x ≤ 1
  · rcases cap_cases b a with rfl|⟨j,rfl⟩
    · simp
    rw [dist_eq_one_iff_adj.mpr (cap_adj n b j),tip_height]
  have e : ∃ i ≤ n, level b x = i+2 := ⟨level b x-2,by omega,by omega⟩
  obtain ⟨i,u,v⟩ := e
  clear h a
  induction i generalizing x with
  | zero =>
    obtain ⟨y,rfl⟩ := row_cases b u v
    have d := (connected g).dist_triangle (u := pole n b) (v := upstream n b 0 y)
      (w := row n b 0 y)
    rw [dist_eq_one_iff_adj.mpr (wire_adj b u y).symm] at d
    rw [v]
    apply d.trans
    rcases y with ⟨_|_,j⟩ <;>
      simp only [upstream,dist_eq_one_iff_adj.mpr (cap_adj n b _)] <;> decide
  | succ i ih =>
    obtain ⟨y,rfl⟩ := row_cases b u v
    have d := (connected g).dist_triangle (u := pole n b) (v := upstream n b (i+1) y)
      (w := row n b (i+1) y)
    rw [dist_eq_one_iff_adj.mpr (wire_adj b u y).symm] at d
    have z := ih (upstream n b (i+1) y) (by omega) (before_height b u y)
    rw [before_height b u y] at z
    omega

theorem throat_ball (g : 12 ≤ n) (b : Bool) (x : V n) (h : x ∈ throat n b) :
    (graph n).dist (pole n b) x ≤ 12 := by
  have y : level b x ≤ 5 := by
    rcases Finset.mem_insert.mp h with rfl|c
    · rw [row_height _ (by omega : 3 ≤ n)]
    rcases Finset.mem_union.mp c with e|e
    · obtain ⟨_|t,_,rfl⟩ := Finset.mem_image.mp e <;> cases b <;> simp [level,altitude]
    obtain ⟨⟨i,l⟩,_,rfl⟩ := Finset.mem_image.mp e
    rw [row_height _ (by omega : i.val ≤ n)]
    omega
  exact (near_pole g b x (by omega)).trans (by omega)

end
end FourColor.Augment.Local.Polar
