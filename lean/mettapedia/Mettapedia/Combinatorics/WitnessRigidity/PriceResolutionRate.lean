import Mettapedia.Combinatorics.WitnessRigidity.PriceResolutionModel

/-!
# Positive price resolution can approach the exact capacity arbitrarily closely
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PriceResolution
open Finset Priced SpokeFit TropicalMenu PatternRate
open scoped Classical

open Filter Topology
variable {I W X : Type*} {R : W → X → Prop} {p : W → X → ℝ}
  {w : I → W} {x : I → X} {δ : ℝ} {n m k : ℕ}
variable [Fintype W] {b : ℝ}

noncomputable def robust (R : W → X → Prop) (p : W → X → ℝ) (δ : ℝ) (n : ℕ) :=
  stable (repeatTest R n) (total p n) δ

omit [Fintype W] in
theorem Gap.weak (a : Gap R p δ w x) (h : 0 < δ) (i j) (e : R (w j) (x i)) :
    p (w i) (x i) ≤ p (w j) (x i) := by
  simpa using (a.localize h).weak i j e

omit [Fintype W] in
theorem Gap.append {J : Type*} {a : I → Fin n → W} {b : J → Fin m → W}
    {y : I → Fin n → X} {z : J → Fin m → X}
    (l : Gap (repeatTest R n) (total p n) δ a y)
    (r : Gap (repeatTest R m) (total p m) δ b z) (hδ : 0 < δ) :
    Gap (repeatTest R (n+m)) (total p (n+m)) δ
      (fun i : I × J => Fin.append (a i.1) (b i.2))
      (fun i => Fin.append (y i.1) (z i.2)) := by
  refine ⟨fun i => ((PatternRate.append R n m).test _ _ _ _).mpr ⟨l.1 _,r.1 _⟩,?_⟩
  intro i j e ne
  obtain ⟨f,g⟩ := ((PatternRate.append R n m).test _ _ _ _).mp e
  rw [total_append,total_append]
  by_cases a : j.1 = i.1
  · have u : j.2 ≠ i.2 := fun v => ne (Prod.ext a v)
    linarith [l.weak hδ i.1 j.1 f,r.2 i.2 j.2 g u]
  linarith [l.2 i.1 j.1 f a,r.weak hδ i.2 j.2 g]

theorem super (R : W → X → Prop) (p : W → X → ℝ) (h : 0 < δ) (n m : ℕ) :
    robust R p δ n * robust R p δ m ≤ robust R p δ (n+m) := by
  obtain ⟨_,_,a⟩ := attain (repeatTest R n) (total p n) δ
  obtain ⟨_,_,b⟩ := attain (repeatTest R m) (total p m) δ
  simpa only [robust,Fintype.card_prod,Fintype.card_fin] using (a.append b h).bound h

theorem limit (R : W → X → Prop) (p : W → X → ℝ) (h : 0 < δ)
    (e : Envelope (copies R p) b) : ∃ c, Envelope (robust R p δ) c ∧ c ≤ b := by
  by_cases yes : ∃ w x, R w x
  · obtain ⟨w,x,ok⟩ := yes
    have pos (i : ℕ) : 0 < robust R p δ i := by
      have a : Gap (repeatTest R i) (total p i) δ
          (fun _ : Unit => fun _ => w) (fun _ => fun _ => x) :=
        ⟨fun _ _ => ok,fun j k _ n => (n (Subsingleton.elim _ _)).elim⟩
      apply Nat.succ_le_iff.mp
      simpa only [Fintype.card_unit,robust] using a.bound h
    obtain ⟨c,f⟩ := growth (u := Fintype.card W) pos (super R p h) (by
      intro i
      simpa only [robust,card_univ,Fintype.card_fun,Fintype.card_fin] using
        (stable_le (R := repeatTest R i) (p := total p i) h).trans width_le_card)
    exact ⟨c,f,le_of_tendsto_of_tendsto f.2.2 e.2.2 (Eventually.of_forall fun _ =>
      Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr (stable_le h)) (by positivity))⟩
  have z (i : ℕ) (hi : 0 < i) : robust R p δ i = 0 := by
    obtain ⟨_,_,a⟩ := attain (repeatTest R i) (total p i) δ
    by_contra ht
    exact yes ⟨_,_,a.1 ⟨0,Nat.pos_of_ne_zero ht⟩ ⟨0,hi⟩⟩
  refine ⟨0,⟨le_rfl,fun i hi => by simp [z i hi,zero_pow hi.ne'],?_⟩,e.1⟩
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop 0] with i hi
  simp only [root,z i hi,Nat.cast_zero,Real.zero_rpow (by positivity : (i : ℝ)⁻¹ ≠ 0)]

theorem approach (e : Envelope (copies R p) b) {l : ℝ} (lt : l < b) :
    ∃ δ c : ℝ, 0 < δ ∧ Envelope (robust R p δ) c ∧ l < c ∧ c ≤ b := by
  obtain ⟨i,u,hi⟩ := ((e.2.2.eventually (lt_mem_nhds lt)).and (eventually_gt_atTop 0)).exists
  obtain ⟨δ,h,eq⟩ := recover (repeatTest R i) (total p i)
  obtain ⟨c,f,le⟩ := limit R p h e
  refine ⟨δ,c,h,f,lt_of_lt_of_le u ?_,le⟩
  have up : (copies R p i : ℝ) ≤ c^i := by
    simpa only [copies,robust,eq] using f.2.1 i hi
  exact (Real.rpow_le_rpow (Nat.cast_nonneg _) up (by positivity : 0 ≤ (i : ℝ)⁻¹)).trans_eq
    (Real.pow_rpow_inv_natCast f.1 hi.ne')

end Mettapedia.Combinatorics.WitnessRigidity.PriceResolution
