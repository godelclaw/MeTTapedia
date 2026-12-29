import MettapediaFourColor.LocalPortTurnRow

/-!
# Intervals of two opposite the middle of a row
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


/-- S consists of a component of fives. Its induced graph contains no
triangles. The other components may have triangles. -/
structure Strip (G : SimpleGraph W) [G.LocallyFinite] (s : Finset W) : Prop where
  five : ∀ ⦃p⦄, p ∈ s → G.degree p = 5
  border : ∀ ⦃p z⦄, p ∈ s → G.Adj p z → z ∉ s → 6 ≤ G.degree z
  free : ∀ ⦃p q z⦄, p ∈ s → q ∈ s → G.Adj p q → G.Adj p z → G.Adj q z → z ∉ s

/-- The gap and the first, second and following positions identify
a maximal run of exactly two marked neighbours of z. -/
def Dimer (R : Data G) (s : Finset W) (z p : W) :=
  p ∈ starts R s z ∧ ∃ q ∈ s, Corner R z q p ∧ ∃ v ∉ s, Corner R z v q

def pairs (R : Data G) (s : Finset W) (z : W) :=
  (starts R s z).filter (Dimer R s z)

omit [Fintype W] [G.LocallyFinite] [DecidableEq W] in
theorem mem_pairs : p ∈ pairs R s z ↔ Dimer R s z p :=
  ⟨fun m => (Finset.mem_filter.mp m).2,fun e => Finset.mem_filter.mpr ⟨e.1,e⟩⟩

def Broadside (R : Data G) (h z p : W) :=
  ∃ q, Corner R z q p ∧ Corner R h p q

include geo in
omit [DecidableEq W] [Fintype W] in
theorem unique (l : Broadside R h z p) (m : Broadside R x z p) : h = x := by
  obtain ⟨q,a,b⟩ := l
  obtain ⟨v,e,f⟩ := m
  have eq := corner_left_unique a e
  subst v
  exact corner_right_unique (b.rotate R geo.triangular) (f.rotate R geo.triangular)

def fee (d u r : ℕ) : ℤ :=
  if d ≤ 6 then 0
  else if u = 2 ∧ r = 2 ∧ d ≤ 8 then 0
  else if (u = 3 ∧ r = 2 ∧ d = 7) ∨ (u = 2 ∧ r = 2 ∧ d = 9) then 1
  else 2

def price (R : Data G) (s : Finset W) (z : W) : ℤ :=
  fee (G.degree z) (spokesIn G sᶜ z).card (starts R s z).card

theorem limits : 0 ≤ price R s z ∧ price R s z ≤ 2 := by
  unfold price fee
  split_ifs <;> decide

def gifts (R : Data G) (s : Finset W) (h : W) :=
  (sᶜ ×ˢ (Finset.univ : Finset W)).filter fun k =>
    Dimer R s k.1 k.2 ∧ Broadside R h k.1 k.2

omit [G.LocallyFinite] in
theorem gift : (z,p) ∈ gifts R s h ↔ z ∉ s ∧ Dimer R s z p ∧ Broadside R h z p := by
  simp [gifts]

def receipt (R : Data G) (s : Finset W) (h : W) : ℤ :=
  ∑ k ∈ gifts R s h, price R s k.1

theorem positive : 0 ≤ receipt R s h := Finset.sum_nonneg fun _ _ => limits.1

def cost (R : Data G) (s : Finset W) (z : W) : ℤ :=
  (pairs R s z).card * price R s z

include geo in
theorem accounting (s : Finset W) :
    ∑ h ∈ sᶜ, receipt R s h ≤ ∑ z ∈ sᶜ, cost R s z := by
  let bank := (sᶜ ×ˢ (Finset.univ : Finset W)).filter fun k => Dimer R s k.1 k.2
  have total : ∑ k ∈ bank, price R s k.1 = ∑ z ∈ sᶜ, cost R s z := by
    unfold bank cost
    rw [Finset.sum_filter,Finset.sum_product]
    refine Finset.sum_congr rfl fun z _ => ?_
    have eq : Finset.univ.filter (Dimer R s z) = pairs R s z := by
      ext p
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,mem_pairs]
    rw [← Finset.sum_filter,eq]
    simp
  rw [← total]
  have sub (h) : gifts R s h = bank.filter (fun k => Broadside R h k.1 k.2) := by
    ext ⟨z,p⟩
    simp [bank,gifts,and_assoc]
  simp only [receipt,sub,Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun k _ => ?_
  have one : (sᶜ.filter fun h => Broadside R h k.1 k.2).card ≤ 1 :=
    Finset.card_le_one.mpr fun _ e _ f =>
      unique geo (Finset.mem_filter.mp e).2 (Finset.mem_filter.mp f).2
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  exact mul_le_of_le_one_left limits.1 (by exact_mod_cast one)

end
end FourColor.Augment.Local.Port.Dual.Moment.Pentads.Curvature.Seam
