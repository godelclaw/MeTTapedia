import MettapediaFourColor.LocalPortSeamLedger

/-!
# How much a hub owes for its short intervals
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Pentads.Curvature.Seam
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap EvenWheelBoundaryReading
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
variable {W : Type} {G : SimpleGraph W} {R : Data G}
  {s : Finset W} {h p q x y z u v a b c e f j : W}
  [Fintype W] [G.LocallyFinite] [DecidableEq W] (geo : WheelGeometricDomain.Data R)
  {d : ℕ} [NeZero d] {r : Fin d → W}


omit [Fintype W] [G.LocallyFinite] [DecidableEq W] in
theorem starts_sub (R : Data G) (s : Finset W) (x : W) :
    starts R s x ⊆ spokesIn G s x := Finset.filter_subset _ _

omit [Fintype W] [G.LocallyFinite] [DecidableEq W] in
theorem pairs_sub (R : Data G) (s : Finset W) (x : W) :
    pairs R s x ⊆ starts R s x := Finset.filter_subset _ _

include geo
theorem num_runs : (starts R s x).card ≤ (spokesIn G sᶜ x).card := by
  rw [same_runs geo]
  exact Finset.card_le_card (starts_sub ..)

omit [Fintype W] [DecidableEq W] in
theorem all_pairs [Finite W] (someRun : 0 < (starts R s x).card)
    (all : starts R s x ⊆ pairs R s x) :
    (spokesIn G s x).card ≤ 2 * (starts R s x).card := by
  obtain ⟨t,i⟩ := Finset.card_pos.mp someRun
  obtain ⟨_,u,f,m⟩ := mem_starts.mp i
  have n := geo.minimum_degree x
  have : NeZero (G.degree x) := ⟨by omega⟩
  obtain ⟨r,o,z⟩ := RimAt.around geo rfl f.2.1
  let next (p : W) := if e : G.Adj x p then r ((o.covers e).choose+1) else p
  have nxt (j) : next (r j) = r (j+1) := by
    have d := o.spoke j
    simp only [next,dite_eq_left d,o.dist (o.covers d).choose_spec]
  let a := starts R s x
  have sub (j : Fin (G.degree x)) (h : r j ∈ s) :
      r j ∈ a ∨ ∃ l, r l ∈ a ∧ j = l + 1 := by
    obtain ⟨i,hi⟩ := j
    induction i with
    | zero =>
      have : (⟨0,hi⟩ : Fin (G.degree x)) = 0 := Fin.ext (by simp)
      rw [this,z] at h
      exact (m h).elim
    | succ i ih =>
      let k : Fin (G.degree x) := ⟨i,by omega⟩
      have plus : (⟨i+1,hi⟩ : Fin (G.degree x)) = k+1 := by
        apply Fin.ext
        simp [k,Fin.val_add,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt (by omega : 1 < G.degree x)]
      rw [plus] at h ⊢
      by_cases last : r k ∈ s
      · rcases ih k.isLt last with y|⟨l,y,b⟩
        · exact .inr ⟨k,y,rfl⟩
        change k = l + 1 at b
        obtain ⟨_,q,_,q₁,v,w,v₁⟩ := mem_pairs.mp (all y)
        have eq : r k = q := by rw [b]; exact corner_left_unique (o.order l) q₁
        have endrow : r (k+1) = v := corner_left_unique (o.order k) (eq.symm ▸ v₁)
        exact (w (endrow ▸ h)).elim
      exact .inl (mem_starts.mpr ⟨h,_,o.order k,last⟩)
  have size : spokesIn G s x ⊆ a ∪ a.image next := by
    intro b hb
    obtain ⟨m,e⟩ := mem_spokesIn.mp hb
    obtain ⟨j,rfl⟩ := o.covers e
    rcases sub j m with k|⟨l,t,rfl⟩
    · exact Finset.mem_union.mpr (.inl k)
    exact Finset.mem_union.mpr (.inr (Finset.mem_image.mpr ⟨r l,t,nxt l⟩))
  apply (Finset.card_le_card size).trans
  apply (Finset.card_union_le ..).trans
  rw [two_mul]
  exact Nat.add_le_add_left Finset.card_image_le _

/-- All but two ways of overspending are ruled out by the bill alone.
In the last case there is one short interval and all other marked
neighbours lie in the other interval. -/
theorem debt
    (extra : 0 < 2 * weight G sᶜ x + cost R s x) :
    (0 < weight G sᶜ x ∧ cost R s x = 0) ∨
    ((spokesIn G sᶜ x).card = 2 ∧ 9 ≤ G.degree x ∧
     (pairs R s x).Nonempty ∧
     2 * weight G sᶜ x + cost R s x ≤ if G.degree x = 9 then 1 else 2) := by
  have bal := valence (G := G) s x
  have dim := Finset.card_le_card (pairs_sub R s x)
  have nr := num_runs (s := s) (x := x) geo
  have eq := measure geo sᶜ x
  rw [← same_runs geo] at eq
  have priceMax := limits (R := R) (s := s) (z := x)
  have cap : cost R s x ≤ 2 * ((pairs R s x).card : ℤ) := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left priceMax.2 (by simp)
  have too : 2 * weight G sᶜ x + cost R s x ≤
      12 - 2 * (spokesIn G sᶜ x).card - 2 * ((starts R s x).card : ℤ) := by omega
  by_cases free : cost R s x = 0
  · exact .inl ⟨by omega,free⟩
  by_cases z : (pairs R s x).card = 0
  · have eqzero : cost R s x = 0 := by simp [cost,z]
    exact .inl ⟨by omega,eqzero⟩
  have nz : 0 < (starts R s x).card := by omega
  have bound : 2 * (starts R s x).card < (spokesIn G s x).card →
      (pairs R s x).card < (starts R s x).card := by
    intro more
    by_contra v
    have same := Finset.eq_of_subset_of_card_le (pairs_sub R s x) (le_of_not_gt v)
    exact more.not_ge (all_pairs geo nz (by rw [same]))
  have high : 7 ≤ G.degree x := by
    by_contra! h
    have zero : price R s x = 0 := by unfold price fee; rw [ite_eq_left (by omega)]
    exact free (by simp [cost,zero])
  have runs : (starts R s x).card = 2 := by omega
  have one : (pairs R s x).card = 1 ∧ (spokesIn G sᶜ x).card = 2 := by
    by_cases sm : (spokesIn G sᶜ x).card = 3 ∧ G.degree x = 7
    · have value : price R s x = 1 := by simp [price,fee,sm.1,runs,sm.2]
      simp only [cost,value,mul_one] at extra
      omega
    omega
  have big : 9 ≤ G.degree x := by
    by_contra! h
    have value : price R s x = 0 := by
      unfold price fee
      split_ifs <;> omega
    simp only [cost,value,mul_zero] at extra
    omega
  refine .inr ⟨one.2,big,Finset.card_pos.mp (by omega),?_⟩
  split
  next nine =>
    have value : price R s x = 1 := by simp [price,fee,one.2,runs,nine]
    simp only [cost,value,mul_one]
    omega
  omega

end
end FourColor.Augment.Local.Port.Dual.Moment.Pentads.Curvature.Seam
