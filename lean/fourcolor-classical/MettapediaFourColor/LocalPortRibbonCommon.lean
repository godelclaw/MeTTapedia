import MettapediaFourColor.LocalPortRibbonLift

/-!
# A common nonzero boundary sum forces a joint repair
-/
namespace FourColor.Augment.Local.Port.Vertex.Tally.Ribbon
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open Port.Dual Dual.Moment RimWord
open Crown (ink)
namespace Joint
variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {z : Fin 6 → W} {w : Word 6}
  {a : Ink} {i j : Fin 6} {kind left : Bool}

open Vertex.Cube Triad.Gram

variable {A : Type*} [AddCommGroup A] {I J : Type*} [Fintype I] [Fintype J]

/-- The two deposits must agree as functions on all sites, including
the ones outside the six-cycle, where they must both vanish. -/
def Match (z : Fin 6 → W) (u v : W → A) :=
  u = v ∧ (∀ t, u t ≠ 0 → ∃ j, z j = t) ∧ ∃ t, u t ≠ 0

theorem separate [Finite W] (eq : Separate H p q z ℤ)
    (h : I → Spot H) (s : I → A) (h' : J → Spot H) (s' : J → A)
    (u : Clear (Mark p) h) (v : Clear (Mark q) h') :
    ¬ Match z (deposit h s) (deposit h' s') := by
  let _ := Fintype.ofFinite W
  rintro ⟨same,rim,t,nonzero⟩
  let test (j : Fin 6) : ℤ := if z j = t then 1 else 0
  obtain ⟨f,g,a,b,c⟩ := eq test
  have zero : ∑ i, (f i + g i) • deposit h s i = 0 := by
    simp only [add_smul,Finset.sum_add_distrib,cancel h s u a,zero_add]
    rw [same]
    exact cancel h' s' v b
  rw [Finset.sum_eq_single t] at zero
  · obtain ⟨j,r⟩ := rim _ nonzero
    have e : f t + g t = 1 := by rw [← r,c]; simp [test,r]
    rw [e,one_smul] at zero
    exact nonzero zero
  · intro i _ ne
    by_cases b : deposit h s i = 0
    · rw [b,smul_zero]
    obtain ⟨j,rfl⟩ := rim _ b
    rw [c,show test j = 0 from ite_eq_right ne,zero_smul]
  simp

/-- Two arbitrary collections, even in different colourings, can
force a single component switch to yield a joint fill in one of them. -/
theorem hit [Finite W] (d : Divides H z) (e : ∀ i, H.Adj (z i) (z (i + 1)))
    (a : Vertex.Proper H p) (b : Vertex.Proper H q)
    (u : p ∘ z = face true) (v : q ∘ z = face false)
    (h : I → Spot H) (s : I → A) (h' : J → Spot H) (s' : J → A)
    (ph : Clear (Mark p) h) (qh : Clear (Mark q) h')
    (same : Match z (deposit h s) (deposit h' s')) :
    ∃ r, (Vertex.Step H p r ∨ Vertex.Step H q r) ∧ Chamber.Fill (r ∘ z) := by
  by_contra no
  exact separate (split d e a b u v (fun r k t => no ⟨r,k,t⟩)) h s h' s' ph qh same

def Allows (H : SimpleGraph W) (z : Fin 6 → W) (p : W → Ink) (h : I → Spot H) :=
  ∃ d : Ink, d ≠ 0 ∧ ¬ Conflict H p (ink 3) d (· ∈ Set.range z) (Support h)

omit [Fintype I] in
theorem ready (ok : Vertex.Proper H p) (h : I → Spot H) (allow : Allows H z p h) :
    ∃ q d, Phase H p q d ∧ q ∘ z = p ∘ z ∧ Clear (Mark q) h := by
  obtain ⟨d,nz,e⟩ := allow
  obtain ⟨q,a,b,c⟩ := (clear_iff ok nz).mpr e
  refine ⟨q,d,a,funext (fun j => b _ (Set.mem_range_self j)),fun i => ?_⟩
  exact ⟨c _ ⟨i,.inl rfl⟩,c _ ⟨i,.inr (.inl rfl)⟩,c _ ⟨i,.inr (.inr rfl)⟩⟩

/-- The preparatory choices are alternatives, each made with its
own complete field. Only one history is needed for the repair. -/
theorem attack [Finite W] (d : Divides H z) (e : ∀ i, H.Adj (z i) (z (i + 1)))
    (a : Vertex.Proper H p) (b : Vertex.Proper H q)
    (u : p ∘ z = face true) (v : q ∘ z = face false)
    (h : I → Spot H) (s : I → A) (h' : J → Spot H) (s' : J → A)
    (ph : Allows H z p h) (qh : Allows H z q h')
    (same : Match z (deposit h s) (deposit h' s')) :
    ∃ t r c, (Phase H p t c ∨ Phase H q t c) ∧ Vertex.Step H t r ∧ Chamber.Fill (r ∘ z) := by
  obtain ⟨k,c,m,f,i⟩ := ready a h ph
  obtain ⟨l,c',n,g,j⟩ := ready b h' qh
  obtain ⟨r,k',fill⟩ :=
    hit d e m.2.1 n.2.1 (f.trans u) (g.trans v) h s h' s' i j same
  rcases k' with first|second
  · exact ⟨k,r,c,.inl m,first,fill⟩
  exact ⟨l,r,c',.inr n,second,fill⟩

end Joint

end
end FourColor.Augment.Local.Port.Vertex.Tally.Ribbon
