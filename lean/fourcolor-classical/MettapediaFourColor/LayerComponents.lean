import MettapediaFourColor.LayerParity

/-! # The component test and the freedom in a layer colouring -/

namespace FourColor.Layer
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open LayerParity GoertzelV24RotationCycleSpace
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {V : Type} (G : SimpleGraph V) (p : V → F2)

def horizontal : SimpleGraph V where
  Adj u v := G.Adj u v ∧ p u = p v
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

abbrev Part := (horizontal G p).ConnectedComponent
abbrev part := (horizontal G p).connectedComponentMk

def Alternates (q : V → F2) := ∀ ⦃u v⦄, (horizontal G p).Adj u v → q u ≠ q v

def Same (x : V → F2) := ∀ ⦃u v⦄, (horizontal G p).Adj u v → x u = x v

theorem factors (x : V → F2) :
    Same G p x ↔ ∃ f : Part G p → F2, ∀ v, x v = f (part G p v) := by
  constructor
  · intro h
    have walk (u v : V) (w : (horizontal G p).Walk u v) : x u = x v := by
      induction w with
      | nil => rfl
      | cons a _ ih => exact (h a).trans ih
    exact ⟨ConnectedComponent.lift x (fun u v w _ => walk u v w), fun _ => rfl⟩
  · rintro ⟨f,h⟩ u v a
    rw [h u,h v,show part G p u = part G p v from ConnectedComponent.sound a.reachable]

def paint (q : V → F2) (f : Part G p → F2) (v : V) : Color :=
  (p v, q v + f (part G p v))

/-- The flips are independent between components and forced to agree within one. -/
theorem phases (q : V → F2) (a : Alternates G p q) (r : V → F2) :
    Alternates G p r ↔ ∃ f : Part G p → F2, ∀ v, r v = (paint G p q f v).2 := by
  constructor
  · intro b
    have h : Same G p (fun v => r v + q v) := by
      intro u v e
      exact (by decide +kernel : ∀ i j k l : F2, i ≠ j → k ≠ l → i+k=j+l)
        _ _ _ _ (b e) (a e)
    obtain ⟨f,hf⟩ := (factors G p _).mp h
    refine ⟨f,fun v => ?_⟩
    change r v = q v + f (part G p v)
    rw [← hf]
    exact (by decide +kernel : ∀ i j : F2, i = j+(i+j)) _ _
  · rintro ⟨f,h⟩ u v e
    rw [h u,h v]
    simp only [paint,show part G p u = part G p v from ConnectedComponent.sound e.reachable]
    exact fun eq => a e (add_right_cancel eq)

def colouring (q : V → F2) (a : Alternates G p q) (f : Part G p → F2) :
    G.Coloring Color :=
  .mk (paint G p q f) fun {_ _} e h =>
    (phases G p q a (fun v => (paint G p q f v).2)).mpr ⟨f,fun _ => rfl⟩
      ⟨e,congrArg Prod.fst h⟩ (congrArg Prod.snd h)

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
  (rot : Data G)
local notation "R" => rot.toRotationSystem

theorem extends_iff (q : V → F2) : Extends R p q ↔ Alternates G p q := by
  constructor
  · intro h u v e
    exact h ⟨(u,v),e.1⟩ e.2
  · intro h d same
    exact h ⟨d.adj,same⟩

private theorem diff_zero (x : V → F2) (d : G.Dart) :
    diff R x ((R).edgeOf d) = 0 ↔ x d.fst = x d.snd := by
  rw [diff_dart]
  exact (by decide +kernel : ∀ a b : F2, a+b=0 ↔ a=b) _ _

theorem balanced_union : Balanced R p ↔
    ∀ x, Same G p x → ∑ v, (G.degree v : F2) * x v = 0 := by
  unfold LayerParity.Balanced
  simp only [EulerianSimpleColouring.degree]
  apply forall_congr'
  intro x
  refine imp_congr ?_ Iff.rfl
  constructor
  · intro h u v e
    let d : G.Dart := ⟨(u,v),e.1⟩
    exact (diff_zero G rot x d).mp (h _ ((diff_zero G rot p d).mpr e.2))
  · intro h e
    obtain ⟨d,rfl⟩ := show ∃ d, (R).edgeOf d = e from ⟨_,chosenDart_edgeOf R e⟩
    rw [diff_zero,diff_zero]
    exact fun he => h ⟨d.adj,he⟩

attribute [local instance] Classical.propDecidable

def EvenParts : Prop :=
  ∀ c : Part G p, Even (Finset.univ.filter fun v => part G p v = c ∧ Odd (G.degree v)).card

omit [DecidableEq V] in
private theorem count (c : Part G p) :
    (∑ v : V, if part G p v = c then (G.degree v : F2) else 0) =
      ((Finset.univ.filter fun v => part G p v = c ∧ Odd (G.degree v)).card : F2) := by
  rw [← Finset.sum_boole]
  apply Finset.sum_congr rfl
  intro v _
  by_cases a : part G p v = c
  · simp only [a,ite_true,true_and]
    rcases Nat.even_or_odd (G.degree v) with e|o
    · rw [ite_eq_right (Nat.not_odd_iff_even.mpr e), e.natCast_zmod_two]
    · rw [ite_eq_left o]
      obtain ⟨k,hk⟩ := o
      rw [hk]
      simp
  · simp [a]

theorem balanced_parts : Balanced R p ↔ EvenParts G p := by
  rw [balanced_union]
  constructor
  · intro h c
    let f : Part G p → F2 := fun i => if i = c then 1 else 0
    have sum := h (fun v => f (part G p v)) ((factors G p _).mpr ⟨f,fun _ => rfl⟩)
    simp only [f,mul_ite,mul_one,mul_zero] at sum
    rw [count] at sum
    exact even_iff_two_dvd.mpr ((ZMod.natCast_eq_zero_iff _ _).mp sum)
  · intro h x hx
    obtain ⟨f,hf⟩ := (factors G p x).mp hx
    let : Fintype (Part G p) := Fintype.ofFinite _
    rw [← Finset.sum_fiberwise Finset.univ (part G p)]
    refine Finset.sum_eq_zero fun c _ => ?_
    have z := (count G p c).trans (h c).natCast_zmod_two
    rw [← Finset.sum_filter] at z
    calc
      _ = (∑ v with part G p v = c, (G.degree v : F2)) * f c := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun v hv => by rw [hf,(Finset.mem_filter.mp hv).2]
      _ = 0 := by rw [z,zero_mul]

theorem sphere (s : SphericalSixStarSupply.Sphere G rot) :
    (∃ q, Alternates G p q) ↔ Mixed R p ∧ EvenParts G p := by
  simp only [← extends_iff G p rot,← balanced_parts G p rot]
  exact criterion R (EulerianSphere.ofSimple rot s) p

end
end FourColor.Layer
