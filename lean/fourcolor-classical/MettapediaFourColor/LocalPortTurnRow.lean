import MettapediaFourColor.LocalPortTurnFives
/-!
# Exposure of a long consecutive row

At a positive boundary vertex the unmarked neighbours occupy at most
one interval of at most three spokes. Read the marked run from its
first vertex. The length of this run has no fixed upper bound.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Pentads.Curvature
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap EvenWheelBoundaryReading
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {W : Type} {G : SimpleGraph W} {R : Data G}
  {t s u : Finset W} {h x y : W} {p q r : W → Ink}

attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

open FourColor.Augment.Local.Port.Height.Flood (Fives)

variable [Fintype W] [G.LocallyFinite] [DecidableEq W] (geo : WheelGeometricDomain.Data R)

include geo

theorem one_interval (h : 0 < weight G sᶜ x) : (starts R s x).card ≤ 1 := by
  rw [same_runs geo]
  have sub : starts R sᶜ x ⊆ spokesIn G sᶜ x :=
    fun _ m => mem_spokesIn.mpr ⟨(mem_starts.mp m).1, (mem_starts.mp m).2.choose_spec.1.1⟩
  have := Finset.card_le_card sub
  rw [measure geo] at h
  omega

omit [Fintype W] [DecidableEq W] in
theorem first_strip [Finite W] {d : ℕ} [NeZero d] (deg : G.degree x = d)
    (link : (spokesIn G s x).Nonempty) (atMost : (starts R s x).card ≤ 1) :
    ∃ r : Fin d → W, RimAt R x r ∧ ∀ i, i.val < (spokesIn G s x).card → r i ∈ s := by
  classical
  let := Fintype.ofFinite W
  by_cases out : (spokesIn G sᶜ x).Nonempty
  · obtain ⟨y,m⟩ := Finset.card_pos.mp (positive_runs geo link out)
    obtain ⟨r,o,a⟩ := RimAt.around geo deg (mem_starts.mp m).2.choose_spec.1.1
    have single (v) (mv : v ∈ starts R s x) : v = r 0 :=
      (Finset.card_le_one.mp atMost _ mv _ m).trans a.symm
    have back (j : Fin d) (v : r j ∈ s) :
        ∀ i : Fin d, i.val ≤ j.val → r i ∈ s := by
      obtain ⟨j,hj⟩ := j
      induction j with
      | zero =>
        intro i l
        have : i = ⟨0,hj⟩ := Fin.ext (by simpa using l)
        exact this.symm ▸ v
      | succ j ih =>
        let t : Fin d := ⟨j,by omega⟩
        have inc : t + 1 = ⟨j+1,hj⟩ := by
          apply Fin.ext
          simp [t,Fin.val_add,Nat.mod_eq_of_lt hj,Nat.mod_eq_of_lt (by omega : 1 < d)]
        have prev : r t ∈ s := by
          by_contra f
          have z := single (r ⟨j+1,hj⟩) (mem_starts.mpr ⟨v,_,inc ▸ o.order t,f⟩)
          have b := congrArg Fin.val (o.dist z)
          simp at b
        intro i l
        by_cases eq : i = ⟨j+1,hj⟩
        · exact eq.symm ▸ v
        apply ih t.isLt prev i
        change i.val ≤ j
        change i.val ≤ j + 1 at l
        simp only [Fin.ext_iff] at eq
        change i.val ≠ j + 1 at eq
        omega
    refine ⟨r,o,?_⟩
    intro i hi
    by_contra f
    let V := (Finset.univ : Finset (Fin i.val)).image (fun j => r ⟨j.val, by omega⟩)
    have sub : spokesIn G s x ⊆ V := by
      intro v mv
      obtain ⟨u,e⟩ := mem_spokesIn.mp mv
      obtain ⟨j,rfl⟩ := o.covers e
      have l : j.val < i.val := lt_of_not_ge (fun z => f (back j u i z))
      exact Finset.mem_image.mpr ⟨⟨j.val,l⟩,Finset.mem_univ _,rfl⟩
    have h : (spokesIn G s x).card ≤ i.val :=
      (Finset.card_le_card sub).trans (Finset.card_image_le.trans (by simp))
    exact (not_le.mpr hi) h
  obtain ⟨y,l⟩ := link
  obtain ⟨r,o,_⟩ := RimAt.around geo deg (mem_spokesIn.mp l).2
  exact ⟨r,o,fun i _ => by
    by_contra f
    exact out ⟨r i,mem_spokesIn.mpr ⟨Finset.mem_compl.mpr f,o.spoke i⟩⟩⟩

theorem first_run {d : ℕ} [NeZero d] (deg : G.degree x = d)
    (link : (spokesIn G s x).Nonempty) (pos : 0 < weight G sᶜ x) :
    ∃ r : Fin d → W, RimAt R x r ∧ ∀ i, i.val < (spokesIn G s x).card → r i ∈ s :=
  first_strip geo deg link (one_interval geo pos)

omit geo in
theorem near_ready (R : Data G) (k : Together G s) (sub : s ⊆ Fives G)
    (few : (remote G s).card < 6) (m : y ∈ s) (e : G.Adj x y) : Ready R x := by
  have five (i) (mi : i ∈ s) := (Finset.mem_filter.mp (sub mi)).2
  have cover : s ⊆ basin R x := k _ ⟨y,m,(Drawn.five (five y m) e.symm .start).mem⟩
    (fun _ a j b f => (Drawn.five (five j b) f.symm (in_basin.mp a)).mem)
  refine lt_of_le_of_lt (Finset.card_le_card ?_) few
  intro i mi
  obtain ⟨all,n,f,b⟩ := Finset.mem_filter.mp mi
  refine Finset.mem_filter.mpr ⟨all,fun l => n (cover l),f,?_⟩
  rintro ⟨j,u⟩
  obtain ⟨z,l⟩ := mem_spokesIn.mp u
  exact b ⟨_,mem_spokesIn.mpr ⟨cover z,l⟩⟩

theorem fan (c : G.Preconnected) (balance : Euler G) (k : Together G s)
    (n : s.Nonempty) (o : s ≠ Finset.univ)
    (few : (remote G s).card < 6) :
    ∃ x ∉ s, ∃ d : ℕ, G.degree x = d ∧
      ∃ _ : NeZero d, ∃ r : Fin d → W, RimAt R x r ∧
        ∀ i, i.val + 3 < d → r i ∈ s := by
  obtain ⟨x,hx,l,w⟩ := pressure geo c balance k n o (Finset.Subset.refl s) few
  have b := positive_boundary geo l w
  have z := geo.minimum_degree x
  have : NeZero (G.degree x) := ⟨by omega⟩
  have v := valence (G := G) s x
  obtain ⟨r,q,h⟩ := first_run geo rfl l w
  exact ⟨x,hx,_,rfl,‹NeZero (G.degree x)›,r,q,fun i hi => h i (by omega)⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Pentads.Curvature
