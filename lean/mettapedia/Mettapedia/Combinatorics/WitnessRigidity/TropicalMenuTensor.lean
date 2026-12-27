import Mettapedia.Combinatorics.WitnessRigidity.TropicalMenuRank

/-!
# Independent addition of costs and multiplication of representative counts
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TropicalMenu
open Finset Priced SpokeFit PatternRate CostDual
open scoped Classical

variable {I W X : Type*} {R : W → X → Prop} {p : W → X → ℝ}
  {w : I → W} {x : I → X} {q : I → ℝ} {ε : ℝ} {n m k : ℕ}
variable [Fintype W]

noncomputable def total (p : W → X → ℝ) (n : ℕ) (u : Fin n → W) (x : Fin n → X) :=
  ∑ i, p (u i) (x i)

noncomputable def copies (R : W → X → Prop) (p : W → X → ℝ) (n : ℕ) :=
  width (repeatTest R n) (total p n) univ

noncomputable def tropical (R : W → X → Prop) (p : W → X → ℝ) (n : ℕ) :=
  rank (repeatTest R n) (total p n)

theorem Local.bound [Fintype I] (a : Local R p w x 0) : Fintype.card I ≤ width R p univ := by
  apply le_width_iff.mpr
  refine ⟨univ.image w,subset_univ _,(card_image_of_injective _ a.rows).trans card_univ,?_⟩
  intro b hb
  obtain ⟨i,_,rfl⟩ := mem_image.mp hb
  refine ⟨x i,a.1 i, fun z hz g le => ?_⟩
  obtain ⟨j,_,rfl⟩ := mem_image.mp hz
  apply congrArg w
  by_contra ne
  exact le.not_gt (by simpa using a.2 i j g ne)

theorem realize (R : W → X → Prop) (p : W → X → ℝ) :
    ∃ (w : Fin (width R p univ) → W) (x : Fin (width R p univ) → X), Local R p w x 0 := by
  have e : shift p 0 = p := by ext; simp [shift]
  obtain ⟨w,x,a⟩ := (local_iff (R := R) (p := p) (u := 0)).mp (le_of_eq
    (congrArg (fun t => width R t univ) e.symm))
  exact ⟨w,x,a⟩

omit [Fintype W] in
theorem total_append (p : W → X → ℝ) (a : Fin n → W) (b : Fin m → W)
    (u : Fin n → X) (v : Fin m → X) :
    total p (n+m) (Fin.append a b) (Fin.append u v) = total p n a u + total p m b v := by
  simp [total,Fin.sum_univ_add]

omit [Fintype W] in
theorem Local.weak (a : Local R p w x q) (i j) (e : R (w j) (x i)) :
    p (w i) (x i) + q i ≤ p (w j) (x i) + q j := by
  by_cases ne : j = i
  · rw [ne]
  exact (a.2 i j e ne).le

omit [Fintype W] in
theorem Local.append {J : Type*} {a : I → Fin n → W} {b : J → Fin m → W}
    {y : I → Fin n → X} {z : J → Fin m → X} {s : J → ℝ}
    (l : Local (repeatTest R n) (total p n) a y q)
    (r : Local (repeatTest R m) (total p m) b z s) :
    Local (repeatTest R (n+m)) (total p (n+m))
      (fun i : I × J => Fin.append (a i.1) (b i.2))
      (fun i => Fin.append (y i.1) (z i.2)) (fun i => q i.1 + s i.2) := by
  refine ⟨fun i => ((PatternRate.append R n m).test _ _ _ _).mpr ⟨l.1 _,r.1 _⟩,?_⟩
  intro i j e ne
  obtain ⟨f,g⟩ := ((PatternRate.append R n m).test _ _ _ _).mp e
  rw [total_append,total_append]
  by_cases h : j.1 = i.1
  · have u : j.2 ≠ i.2 := fun v => ne (Prod.ext h v)
    linarith [l.weak i.1 j.1 f,r.2 i.2 j.2 g u]
  linarith [l.2 i.1 j.1 f h,r.weak i.2 j.2 g]

theorem super (R : W → X → Prop) (p : W → X → ℝ) (n m : ℕ) :
    copies R p n * copies R p m ≤ copies R p (n+m) := by
  obtain ⟨w,x,a⟩ := realize (repeatTest R n) (total p n)
  obtain ⟨v,y,b⟩ := realize (repeatTest R m) (total p m)
  have f := a.append b
  simp only [Pi.zero_apply,zero_add] at f
  simpa only [copies,Fintype.card_prod,Fintype.card_fin] using Local.bound f

end Mettapedia.Combinatorics.WitnessRigidity.TropicalMenu
