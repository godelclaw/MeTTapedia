import MettapediaFourColor.LocalMirror

/-! # Two reflections force a defect in every short interval -/
namespace FourColor.Augment.Local.Mirror
variable {b : Colour → Prop} {p q t : Word} {m a d : ℤ}

theorem Rim.seed (r : Rim m p) (h : half b) (w : ℤ) :
    ∃ i, i < w ∧ b (p i) := by
  by_contra! e
  have hm := r.size
  let z := w - span m
  have rep (n : ℕ) (u : n ≤ m+1) : p (z+2*n) = p z := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [← ih (by omega)]
      generalize hy : z+2*(↑n : ℤ) = y
      have l : y+2 < w := by unfold z span at hy; omega
      rw [show z+2*((↑(n+1 : ℕ)) : ℤ) = y+1+1 by omega]
      by_contra k
      exact h (p y) (p (y+1)) (p (y+1+1)) (r.apart _) (Ne.symm k) (r.apart _)
        (iff_of_false (e _ (by omega)) (e _ (by omega)))
        (iff_of_false (e _ (by omega)) (e _ (by omega)))
  have d := rep (m+1).toNat (by omega)
  rw [show z+2*((m+1).toNat : ℤ) = w-1 by unfold z span; omega] at d
  have e : p z = p (w-1+1) := r.wrap (by simp [z,Int.ModEq])
  exact r.apart (w-1) (d.trans e)

/-- Only the two reflection laws are needed for this part. -/
theorem stride {X : ℤ → Prop} (d : ℤ) (l : 3 ≤ d) (u : Reflects a X)
    (v : Reflects (a + d) X) (x : ℤ) (h : X x) :
    ∃ y, X y ∧ x < y ∧ y ≤ x+2*d+4 := by
  obtain ⟨i,f,r,s⟩ := u x h
  obtain ⟨y,g,o,j⟩ := v i f
  exact ⟨y,g,by omega,by omega⟩

theorem hit {X : ℤ → Prop} {w k : ℤ}
    (next : ∀ i, X i → ∃ j, X j ∧ i < j ∧ j ≤ i + k)
    (x : ℤ) (e : X x) (h : x < w) : ∃ i, w ≤ i ∧ i < w+k ∧ X i := by
  obtain ⟨j,f,u,v⟩ := next x e
  by_cases b : j < w
  · exact hit next j f b
  exact ⟨j,by omega,by omega,f⟩
termination_by (w-x).toNat
decreasing_by omega

theorem every (r : Rim m p) (l : 3 ≤ d) (c : Cap m a p q) (e : Cap m (a + d) p t)
    (h : half b) (w : ℤ) : ∃ i, w ≤ i ∧ i < w+(2*d+4) ∧ b (p i) := by
  obtain ⟨x,g,s⟩ := r.seed h w
  exact hit (fun i a => by
    obtain ⟨j,z,u,v⟩ := stride d l (c.reflects r h) (e.reflects r h) i a
    exact ⟨j,z,u,by omega⟩) x s g

/-- Count distinct positions. Different intervals have disjoint witnesses. -/
theorem many (r : Rim m p) (l : 3 ≤ d) (c : Cap m a p q) (e : Cap m (a + d) p t)
    (h : half b) (n : ℕ) (u : n * (2 * d + 4) ≤ span m) :
    ∃ w : Fin n → ℤ, Function.Injective w ∧
      ∀ i, 0 ≤ w i ∧ w i < span m ∧ b (p (w i)) := by
  let k := 2*d+4
  have hk : 0 < k := by unfold k; omega
  have g (i : Fin n) : ∃ j, (i.val:ℤ)*k ≤ j ∧ j < (i.val:ℤ)*k+k ∧ b (p j) :=
    every r l c e h _
  choose w hw using g
  have cmp (i j : Fin n) (d : i < j) : w i < w j := by
    have q := Int.mul_le_mul_of_nonneg_right
      (show (i.val:ℤ)+1 ≤ (j.val:ℤ) by omega) hk.le
    rw [add_mul,one_mul] at q
    exact (hw i).2.1.trans_le (q.trans (hw j).1)
  refine ⟨w,StrictMono.injective (fun i j d => cmp i j d),fun i => ?_⟩
  have z := Int.mul_le_mul_of_nonneg_right (show (i.val:ℤ)+1 ≤ (n:ℤ) by omega) hk.le
  rw [add_mul,one_mul] at z
  exact ⟨(Int.mul_nonneg (by omega) hk.le).trans (hw i).1,
    (hw i).2.1.trans_le (z.trans u),(hw i).2.2⟩

end FourColor.Augment.Local.Mirror
