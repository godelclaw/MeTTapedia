import MettapediaFourColor.ShoreSpin

/-!
# Both sides of a chordless cycle have consistent directions
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.RingCut
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open Region SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
variable {W : Type} {H : SimpleGraph W} {R : Data H}
  {A B : Set W} {x y u v : W} {k : ℕ} [NeZero k] {z : Fin k → W}

/-- The non-rim vertices are assigned to two sides having no edge
between them. No connectivity of either side is required here. -/
structure Fence (H : SimpleGraph W) (A B : Set W) (z : Fin k → W) : Prop where
  dist : Function.Injective z
  rim : ∀ i, H.Adj (z i) (z (i+1))
  chord : ∀ i j, H.Adj (z i) (z j) → j = i+1 ∨ i = j+1
  width : ∀ i : Fin k, i+1+1 ≠ i
  long : ∀ i : Fin k, i+1+1+1 ≠ i
  outside : ∀ i, z i ∉ A ∧ z i ∉ B
  all : ∀ v, v ∉ A → v ∉ B → ∃ i, z i = v
  apart : Disjoint A B
  cut : ∀ ⦃i j⦄, i ∈ A → j ∈ B → ¬ H.Adj i j

def Site (H : SimpleGraph W) (A B : Set W) (x : W) :=
  (∃ i ∈ A, H.Adj x i) ∧ (∃ j ∈ B, H.Adj x j)

theorem Site.symm (p : Site H A B x) : Site H B A x := ⟨p.2,p.1⟩

theorem Fence.symm (s : Fence H A B z) : Fence H B A z :=
  ⟨s.dist,s.rim,s.chord,s.width,s.long,fun i => (s.outside i).symm,
    fun v b a => s.all v a b,s.apart.symm,fun _ _ b a e => s.cut a b e.symm⟩

theorem Gate.site (g : Gate R A B x y) : Site H A B x := by
  obtain ⟨⟨i,a,h,_⟩,j,b,_,k,_⟩ := g
  exact ⟨⟨i,a,h⟩,j,b,k⟩

theorem Gate.incompatible (g : Gate R A B x y) (d : Disjoint A B) :
    ¬ Gate R B A x y := by
  rintro ⟨⟨j,b,p⟩,_⟩
  obtain ⟨i,a,c⟩ := g.1
  exact Set.disjoint_left.mp d a (unique_start p c ▸ b)

theorem Fence.gap (s : Fence H A B z) (i : Fin k)
    (a : H.Adj (z i) u) (b : H.Adj (z i) v) (au : u ∉ A) (bu : u ∉ B)
    (av : v ∉ A) (bv : v ∉ B) : ¬ H.Adj u v := by
  obtain ⟨j,rfl⟩ := s.all _ au bu
  obtain ⟨l,rfl⟩ := s.all _ av bv
  intro e
  rcases s.chord _ _ a with p|p <;> rcases s.chord _ _ b with q|q
  · exact e.ne (congrArg z (p.trans q.symm))
  · rcases s.chord _ _ e with t|t
    · exact s.long l (by rw [← q,← p,← t])
    · exact a.ne (congrArg z (q.trans t.symm))
  · rcases s.chord _ _ e with t|t
    · exact b.ne (congrArg z (p.trans t.symm))
    · exact s.long j (by rw [← p,← q,← t])
  · exact e.ne (congrArg z (add_right_cancel (p.symm.trans q)))

theorem follow {l : ℕ} [NeZero l] (p : Fin l → Prop) (j : Fin l) : p j →
      (∀ a, p a → p (a+1)) → ∀ t, p t := by
    cases l with
    | zero => exact Fin.elim0 j
    | succ l =>
      intro r next t
      have walk (d : Fin (l+1)) : p (j+d) := by
        induction d using Fin.induction with
        | zero => simpa using r
        | succ d ih =>
          have eq : d.castSucc + 1 = d.succ := by
            apply Fin.ext
            rw [Fin.val_add_one_of_lt (Fin.castSucc_lt_last d)]
            rfl
          rw [← eq,← add_assoc]
          exact next _ ih
      simpa using walk (t-j)

variable [H.LocallyFinite] [Finite W]
omit [Finite W] in
theorem Gate.reverse (g : Gate R A B x y) (tri : Triangular R) :
    Gate R B A y x := by
  obtain ⟨⟨i,a,p⟩,j,b,q⟩ := g
  exact ⟨⟨j,b,Corner.rotate R tri q⟩,i,a,Corner.rotate R tri (Corner.rotate R tri p)⟩

theorem Fence.exit (s : Fence H A B z) (cyclic : R.IsVertexwiseCyclic)
    (tri : Triangular R) (i) (p : Site H A B (z i)) :
    ∃ j, (j = i+1 ∨ i = j+1) ∧ Gate R A B (z i) (z j) := by
  obtain ⟨⟨u,a,e⟩,v,b,f⟩ := p
  obtain ⟨y,h,g,t⟩ := gate cyclic tri s.cut s.apart a b e f (fun _ _ => s.gap i)
  obtain ⟨j,rfl⟩ := s.all y h g
  obtain ⟨_,_,_,l,_⟩ := t.1
  exact ⟨j,s.chord i j l,t⟩

def Oriented (R : Data H) (A B : Set W) (z : Fin k → W) :=
  ∀ i, Gate R A B (z i) (z (i+1))

theorem Fence.forward (s : Fence H A B z) (cyclic : R.IsVertexwiseCyclic)
    (tri : Triangular R) (i) (g : Gate R A B (z i) (z (i + 1))) :
    Oriented R A B z := by
  have move (v) (a : Gate R A B (z v) (z (v+1))) :
      Gate R A B (z (v+1)) (z (v+1+1)) := by
    have r := a.reverse tri
    obtain ⟨w,h,b⟩ := s.exit cyclic tri _ r.site.symm
    rcases h with rfl|e
    · exact b
    obtain rfl : v = w := add_right_cancel e
    exact (b.incompatible s.apart r).elim
  exact follow _ i g move

theorem Fence.directed (s : Fence H A B z) (cyclic : R.IsVertexwiseCyclic)
    (tri : Triangular R) (i) (p : Site H A B (z i)) :
    Oriented R A B z ∨ Oriented R B A z := by
  obtain ⟨j,rfl|rfl,g⟩ := s.exit cyclic tri i p
  · exact .inl (s.forward cyclic tri _ g)
  · exact .inr (s.symm.forward cyclic tri _ (g.reverse tri))

end
end FourColor.Augment.Local.Port.Dual.Moment.RingCut
