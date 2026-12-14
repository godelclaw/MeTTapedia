import MettapediaFourColor.SixContactFrame

/-!
# An isolated ring of six centres exhausts the sphere

No order or global contact bound is required here. The private position
at a centre can touch no other centre on the ring. The shared positions
each touch exactly their own triple. Thus the eighteen positions are
distinct even before counting vertices. Their degrees are exhausted.
-/
namespace FourColor.SixContactCycle

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open FiveRimSaturation OriginalMatchedWheelColouring
noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (rot : Data G) (sph : SphericalSixStarSupply.Sphere G rot)
  (deg : ∀ v, G.degree v = 5 ∨ G.degree v = 6)
  (absent : ¬ HasMatchedSix rot) (filled : Filled G)

include sph deg absent filled in
theorem private_position (P : Row G) {x : V} (five : G.degree x = 5)
    (start : G.Adj x (P.c 0)) (back : ¬ G.Adj x (P.c 5)) (next : ¬ G.Adj x (P.c 1))
    (j : Fin 6) (edge : G.Adj x (P.c j)) : j = 0 := by
  have far {i k : Fin 6} (h : ¬ Side i k) : ¬ G.Adj (P.c i) (P.c k) :=
    fun e => h ((P.adj_iff _ _).mp e)
  have diff (k : Fin 6) : x ≠ P.c k := by
    intro eq
    rw [eq,P.six] at five
    contradiction
  have miss : ¬ G.Adj x (P.c 2) := fun h =>
    (NativeFourCycleChord.four_cycle_chord rot sph deg start (P.step 0) (P.step 1)
      h.symm (diff 1) (P.inj.ne (by decide))).elim next (far (by decide))
  have miss' : ¬ G.Adj x (P.c 4) := fun h =>
    (NativeFourCycleChord.four_cycle_chord rot sph deg start (P.step 5).symm (P.step 4).symm
      h.symm (diff 5) (P.inj.ne (by decide))).elim back (far (by decide))
  have opposite : ¬ G.Adj x (P.c 3) := by
    intro e
    obtain ⟨C,h⟩ := pentagon start (P.step 0) (P.step 1) (P.step 2) e.symm
      (diff 1) (P.inj.ne (by decide)) (P.inj.ne (by decide)) (diff 2).symm
      (P.inj.ne (by decide)) next (far (by decide)) (far (by decide))
      (fun a => miss a.symm) (far (by decide))
    obtain ⟨y,hy,all⟩ := filled C
    have touch (i) := (show G.Adj y (![x,P.c 0,P.c 1,P.c 2,P.c 3] i) by
      have e := all i; rw [h] at e; exact e)
    exact no_four rot sph deg P absent filled hy (touch 1) (touch 2) (touch 3) (touch 4)
  fin_cases j <;> first | rfl | contradiction

variable {P : Row G} (T : ∀ i, Turn P i)

include sph deg absent filled in
theorem owner {i j : Fin 6} (edge : G.Adj (tip T i) (P.c j)) : j = i := by
  have eq := private_position rot sph deg absent filled (P.shift i)
    ((T i).five 4 (by decide) (by decide) deg)
    (by simpa only [Row.shift,add_zero] using ((T i).adj 4).symm)
    (by
      simp only [Row.shift,show i + 5 = i - 1 by fin_cases i <;> decide,← (T i).start]
      exact fun h => (by decide : ¬ Side (4 : Fin 6) 0) (((T i).ring _ _).mp h))
    (by
      simp only [Row.shift,← (T i).stop]
      exact fun h => (by decide : ¬ Side (4 : Fin 6) 2) (((T i).ring _ _).mp h))
    (j-i) (by simpa only [tip,Row.shift,add_sub_cancel] using edge)
  exact sub_eq_zero.mp eq

include sph deg absent filled in
theorem shared_inj : Function.Injective (shared T) := by
  intro i j eq
  have diff := different rot sph deg absent filled T
  have two (k : Fin 6) : shared T (k-1) ≠ shared T (k+1) := by
    have h := flanks rot sph deg absent filled T k
    rw [← h.2,← h.1]
    exact (T k).inj.ne (by decide)
  have skip (k : Fin 6) : shared T k ≠ shared T (k+2) := by
    simpa only [add_sub_cancel_right,show k+1+1 = k+2 by fin_cases k <;> decide] using two (k+1)
  have opposite : shared T i ≠ shared T (i+3) := by
    intro h
    apply no_four rot sph deg (P.shift (i-1)) absent filled
      ((T i).five 1 (by decide) (by decide) deg)
    · simpa only [shared,Row.shift,add_zero] using left T i
    · simpa only [Row.shift,sub_add_cancel] using ((T i).adj 1).symm
    · simp only [Row.shift,show i-1+2 = i+1 by fin_cases i <;> decide]
      exact right T i
    · change G.Adj (shared T i) (P.c (i-1+3))
      rw [h,show i-1+3 = i+3-1 by fin_cases i <;> decide]
      exact left T (i+3)
  have cases : ∀ a b : Fin 6, a = b ∨ b = a+1 ∨ a = b+1 ∨ b = a+2 ∨ a = b+2 ∨ b = a+3 :=
    by decide
  rcases cases i j with e|e|e|e|e|e
  · exact e
  · exact (diff i (by rwa [← e])).elim
  · exact (diff j (by rw [← e]; exact eq.symm)).elim
  · exact (skip i (by rwa [← e])).elim
  · exact (skip j (by rw [← e]; exact eq.symm)).elim
  exact (opposite (by rwa [← e])).elim

include sph deg absent filled in
theorem distinct : Function.Injective (read T) := by
  have own (i j : Fin 6) := @owner V _ _ G rot sph deg absent filled P T i j
  have cs (i j) : P.c i ≠ shared T j := by
    intro e
    have d := P.six i
    rw [e] at d
    exact (by decide : (5 : ℕ) ≠ 6) (((T j).five 1 (by decide) (by decide) deg).symm.trans d)
  have cp (i j) : P.c i ≠ tip T j := by
    intro e
    have d := P.six i
    rw [e] at d
    exact (by decide : (5 : ℕ) ≠ 6) (((T j).five 4 (by decide) (by decide) deg).symm.trans d)
  have ps (i j) : tip T i ≠ shared T j := by
    intro e
    have h := own i j (by rw [e]; exact ((T j).adj 1).symm)
    have h' := own i (j+1) (by rw [e]; exact right T j)
    exact (by fin_cases j <;> decide : j+1 ≠ j) (h'.trans h.symm)
  have pi : Function.Injective (tip T) := by
    intro i j e
    exact (own i j (by rw [e]; exact ((T j).adj 4).symm)).symm
  have si := shared_inj rot sph deg absent filled T
  rintro ⟨k,i⟩ ⟨l,j⟩ h
  fin_cases k <;> fin_cases l
  · exact Prod.ext rfl (P.inj h)
  · exact (cs i j h).elim
  · exact (cp i j h).elim
  · exact (cs j i h.symm).elim
  · exact Prod.ext rfl (si h)
  · exact (ps j i h.symm).elim
  · exact (cp j i h.symm).elim
  · exact (ps i j h).elim
  · exact Prod.ext rfl (pi h)

include sph deg absent filled in
theorem exhaustive : Function.Bijective (read T) := by
  have inj := distinct rot sph deg absent filled T
  have along {u v : V} (walk : G.Walk u v) (start : ∃ x, read T x = u) :
      ∃ y, read T y = v := by
    induction walk with
    | nil => exact start
    | cons e _ ih =>
      obtain ⟨x,eq⟩ := start
      rw [← eq] at e
      obtain ⟨y,_,hit⟩ := neighbours rot sph deg absent filled T inj x _ e
      exact ih ⟨y,hit⟩
  refine ⟨inj,?_⟩
  intro v
  obtain ⟨walk⟩ := sph.connected (P.c 0) v
  exact along walk ⟨C 0,rfl⟩

include sph deg absent filled in
theorem rigid (P : Row G) : Fintype.card V = 18 ∧ Nonempty (ContactBelt.Frame G 6) := by
  let T (i) := Classical.choice (turn rot sph deg P absent i)
  have whole := exhaustive rot sph deg absent filled T
  have size : Fintype.card V = 18 := by
    rw [← Fintype.card_of_bijective whole]
    simp [Label]
  refine ⟨size,recognize rot sph deg absent filled size ?_ P⟩
  intro v
  obtain ⟨⟨k,i⟩,rfl⟩ := whole.2 v
  fin_cases k
  · exact ⟨_,P.step i,P.six _⟩
  · exact ⟨_,((T i).adj 1).symm,P.six i⟩
  · exact ⟨_,((T i).adj 4).symm,P.six i⟩

end
end FourColor.SixContactCycle
