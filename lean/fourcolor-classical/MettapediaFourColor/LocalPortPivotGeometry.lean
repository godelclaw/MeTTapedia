import MettapediaFourColor.LocalPortPivotSigns

/-!
# Two more neighbours at a constrained pivot

A charge can survive only when the two known exterior neighbours
of U have the same colour. The other two colours must therefore
be carried by two more exterior neighbours. H and Z are both
absent from this exterior.
-/
namespace FourColor.Augment.Local.Port.Dual.Rolling.FiveSixFive
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts Moment Pricing
open PlanarCuts.Measure PlanarCuts.Measure.Nine
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

noncomputable section
attribute [local instance] Classical.propDecidable
open Nine.Pivot

variable {W : Type} {H G : SimpleGraph W} {P : (W → Ink) → Prop}
  {p : W → Ink} {z : Fin 9 → W} {f : Fin 4 → W}

/-- The two other neighbours come from this same assignment. -/
def Exposed (H : SimpleGraph W) (z : Fin 9 → W) (p : W → Ink) :=
  Pattern (p ∘ z) ∧ ∃ i j, H.Adj (z 5) i ∧ H.Adj (z 5) j ∧
    Palette (p (z 5)) (p (z 4)) (p i) (p j)

theorem exposed (disk : PlanarCuts H z) (ok : Vertex.Proper H p)
    (sig : Signal H z p) : Exposed H z p := by
  refine ⟨pattern (fun i => ok (disk.rim i)) sig.1, ?_⟩
  have ne : p (z 5) ≠ p (z 4) := (ok (disk.rim 4)).symm
  have choose : ∀ a b : Ink, a ≠ b → ∃ c d, Palette a b c d := by
    unfold Palette
    decide +kernel
  obtain ⟨c,d,t⟩ := choose _ _ ne
  obtain ⟨i,hi,ic⟩ := sig.2 c t.2.1.symm
  obtain ⟨j,hj,jd⟩ := sig.2 d t.2.2.1.symm
  exact ⟨i,j,hi,hj,ic.symm ▸ jd.symm ▸ t⟩

theorem Exposed.six [G.LocallyFinite] (h : Exposed H z p) (real : Real patch H G z f)
    (disk : PlanarCuts H z) (inj : Function.Injective z) : 6 ≤ G.degree (z 5) := by
  classical
  obtain ⟨pat,i,j,hi,hj,_,_,_,ei,ej,ij⟩ := h
  have same : p (z 4) = p (z 6) := pat.matches.2.1
  have di : z 4 ≠ i := fun e => ei (congrArg p e)
  have dj : z 4 ≠ j := fun e => ej (congrArg p e)
  have vi : z 6 ≠ i := fun e => ei (same.trans (congrArg p e))
  have vj : z 6 ≠ j := fun e => ej (same.trans (congrArg p e))
  have different : i ≠ j := fun e => ij (congrArg p e)
  have ends : z 4 ≠ z 6 := inj.ne (by decide)
  have centres : f 0 ≠ f 3 := real.unique.ne (by decide)
  let s : Finset W := {f 0,f 3,z 4,z 6,i,j}
  have size : s.card = 6 := by
    simp [s,centres,real.away,real.free hi.symm,real.free hj.symm,
      di,dj,vi,vj,different,ends]
  have sub : s ⊆ G.neighborFinset (z 5) := by
    intro x hx
    rw [mem_neighborFinset,real.adj]
    simp only [s,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
    · exact .inr ⟨.inl 5,.inr 0,Or.inr (by simp [links]),rfl,rfl⟩
    · exact .inr ⟨.inl 5,.inr 3,Or.inr (by simp [links]),rfl,rfl⟩
    · exact .inl (disk.rim 4).symm
    · exact .inl (disk.rim 5)
    · exact .inl hi
    · exact .inl hj
  rw [← card_neighborFinset_eq_degree, ← size]
  exact Finset.card_le_card sub

variable [Finite W]

theorem exposed_or_finish (real : Real patch H G z f) (disk : PlanarCuts H z)
    (inj : Function.Injective z) (st : Stable H P) (start : Defect G (f 0) (f 3) p)
    (mem : P p) :
    (∃ q, P q ∧ Vertex.Proper G q) ∨ ∃ q, P q ∧ Vertex.Proper H q ∧ Exposed H z q := by
  classical
  let _ := Fintype.ofFinite W
  by_cases done : ∃ q, P q ∧ Vertex.Proper G q
  · exact .inl done
  have positive : 0 < Moment.count P G (f 0) (f 3) := counted.mpr ⟨p,start,mem⟩
  have bound := signal_mass real disk inj ⟨st, fun q h a => done ⟨q,h,a⟩⟩
  have nonempty : 0 < (signals H z P).card := by omega
  obtain ⟨q,y⟩ := Finset.card_pos.mp nonempty
  obtain ⟨allowed,signal⟩ := Finset.mem_filter.mp y
  obtain ⟨ok,yes⟩ := (Finset.mem_filter.mp allowed).2
  exact .inr ⟨q,yes,ok,exposed disk ok signal⟩

end
end FourColor.Augment.Local.Port.Dual.Rolling.FiveSixFive
