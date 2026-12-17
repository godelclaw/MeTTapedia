import MettapediaFourColor.LocalMirrorGraph

/-! # Every solution needs many departures from every two-colour palette -/
namespace FourColor.Augment.Local.Mirror
open SimpleGraph

variable {m : ℕ} {d : ℤ}

theorem rim_ne (m : ℕ) (i : ℤ) : rim m i ≠ rim m (i+1) := by
  intro e
  have a : 0 < span m := by unfold span; omega
  have u := congrArg Fin.val (Sum.inl.inj e)
  have ex : i ≡ i+1 [ZMOD span m] := by
    change (i%span m).toNat = ((i+1)%span m).toNat at u
    have := Int.emod_nonneg i a.ne'
    have := Int.emod_nonneg (i+1) a.ne'
    unfold Int.ModEq; omega
  have t : 0 ≡ 1 [ZMOD span m] := by simpa using ex.sub_right i
  have z := t.eq
  rw [Int.zero_emod,Int.emod_eq_of_lt (by decide : (0:ℤ) ≤ 1) (by unfold span; omega)] at z
  exact zero_ne_one z

theorem boundary (hm : 2 ≤ m) (c : (graph m d).Coloring Colour) :
    Rim m (fun i => c (rim m i)) := by
  refine ⟨by omega,fun i j e => ?_,fun i => ?_⟩
  · apply congrArg c
    exact congrArg Sum.inl (Fin.ext (congrArg Int.toNat e.eq))
  exact c.valid ((fromRel_adj _ _ _).mpr ⟨rim_ne m i,.inl (.cycle _)⟩)

def values (c : (graph m d).Coloring Colour) (b : Bool) : Word :=
  fun i => if h : 0 ≤ i ∧ i < m then c (rail b ⟨i.toNat,by omega⟩) else 0

theorem side (c : (graph m d).Coloring Colour) (b : Bool) (i z : ℤ)
    (l : 0 ≤ i) (u : i < m) (h : sees m (pole d b) i z) :
    values c b i ≠ c (rim m z) := by
  rw [values, dite_eq_left ⟨l,u⟩]
  apply c.valid
  refine (fromRel_adj _ _ _).mpr ⟨by simp [rail,rim],.inl (.side _ _ _ ?_)⟩
  simpa only [Int.toNat_of_nonneg l] using h

theorem read (hm : 2 ≤ m) (c : (graph m d).Coloring Colour) (b : Bool) :
    Cap m (pole d b) (fun i => c (rim m i)) (values c b) := by
  refine ⟨?_,fun j l u => ⟨side c b _ _ l u (.inl rfl),side c b _ _ l u (.inr (.inl rfl))⟩,
    fun j l u => ⟨side c b _ _ l u (.inr (.inr (.inl rfl))),
      side c b _ _ l u (.inr (.inr (.inr (.inl rfl))))⟩,
    side c b _ _ (by omega) (by omega) (.inr (.inr (.inr (.inr ⟨rfl,rfl⟩))))⟩
  intro j l u
  rw [values,values,dite_eq_left ⟨l,by omega⟩,dite_eq_left ⟨by omega,u⟩]
  apply c.valid
  refine (fromRel_adj _ _ _).mpr ⟨?_,.inl (.path _ _ _ (by dsimp; omega))⟩
  intro h
  have t := congrArg Fin.val (congrArg Prod.snd (Sum.inr.inj h))
  dsimp at t; omega

theorem unavoidable (hm : 2 ≤ m) (l : 3 ≤ d) (c : (graph m d).Coloring Colour)
    (i j : Colour) (ne : i ≠ j) (w : ℤ) :
    ∃ x, w ≤ x ∧ x < w+(2*d+4) ∧ c (rim m x) ≠ i ∧ c (rim m x) ≠ j := by
  have v : half (fun x => ¬ pair i j x) := by
    intro x y z u b e r s
    exact pair_half i j ne x y z u b e (not_iff_not.mp r) (not_iff_not.mp s)
  have p := read hm c false
  have q := read hm c true
  rw [show pole d true = pole d false+d by simp [pole]] at q
  obtain ⟨x,h,g,a⟩ := every (boundary hm c) l p q v w
  exact ⟨x,h,g,fun e => a (.inl e),fun e => a (.inr e)⟩

/-- Seam length 12n+15. Even the best complete colouring must use
at least n distinct positions outside any given two colours. -/
theorem separation (n : ℕ) :
    let m := 6*n+6
    (graph m 3).Colorable 4 ∧
    ∀ (c : (graph m 3).Coloring Colour) (i j : Colour), i ≠ j →
      ∃ w : Fin n → ℤ, Function.Injective w ∧
        ∀ x, 0 ≤ w x ∧ w x < span m ∧ c (rim m (w x)) ≠ i ∧ c (rim m (w x)) ≠ j := by
  intro m
  have h : 6 ≤ m := by unfold m; omega
  refine ⟨⟨solution (by unfold m; omega) (by decide) (by omega)⟩,fun c i j ne => ?_⟩
  have v : half (fun x => ¬ pair i j x) := by
    intro x y z u b e r s
    exact pair_half i j ne x y z u b e (not_iff_not.mp r) (not_iff_not.mp s)
  have p := read (by omega) c false
  have q := read (by omega) c true
  rw [show pole 3 true = pole 3 false+3 by simp [pole]] at q
  obtain ⟨w,t,r⟩ := many (boundary (by omega) c) (by decide : (3:ℤ) ≤ 3) p q v n
    (by unfold span m; omega)
  exact ⟨w,t,fun x => ⟨(r x).1,(r x).2.1,fun e => (r x).2.2 (.inl e),
    fun e => (r x).2.2 (.inr e)⟩⟩

end FourColor.Augment.Local.Mirror
