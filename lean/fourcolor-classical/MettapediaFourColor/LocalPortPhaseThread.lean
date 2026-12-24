import MettapediaFourColor.LocalPortPhasePairs

/-!
# Closing an arbitrary collection of zeros in a single direction

The old field is conserved but may vanish. Insert the chosen value
at every zero. Only links carrying one of the other two nonzero
values may be toggled to restore conservation. Component balance
is both necessary and sufficient for this particular operation.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Phase
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} {K : SimpleGraph V} {x y u v : V}
  {a b : Ink} {f k h : Sym2 V → Ink}

def holes (a : Ink) (f : Sym2 V → Ink) (e : Sym2 V) :=
  if f e = 0 then a else 0

def Routed (K : SimpleGraph V) (a : Ink) (f k : Sym2 V → Ink) :=
  Runs (tracks K f a) k ∧ (∀ i j, Bit a (k s(i, j))) ∧ Boundary K (holes a f + k) 0

theorem filled (nz : a ≠ 0) (t : Routed K a f k) (e : K.Adj x y) :
    (f + (holes a f + k)) s(x, y) ≠ 0 := by
  simp only [Pi.add_apply,holes]
  by_cases z : f s(x, y) = 0
  · have off := t.1 (show ¬(tracks K f a).Adj x y from fun b => ((on_track e).mp b).1 z)
    rwa [ite_eq_left z,z,off,add_zero,zero_add]
  rw [ite_eq_right z,zero_add,ne_eq,ink_zero]
  rcases t.2.1 x y with q|q
  · exact fun d => z (d.trans q)
  intro d
  have off : ¬(tracks K f a).Adj x y := fun b => ((on_track e).mp b).2 (d.trans q)
  exact nz (q.symm.trans (t.1 off))

variable [Fintype V] [DecidableRel K.Adj] [DecidableEq V]

theorem bits (g : Geometry K) (a : Ink) (f : Sym2 V → Ink) (i : V) :
    Bit a (amount K (holes a f) i) := by
  have small (e) : Bit a (holes a f e) := by unfold holes; split <;> simp [Bit]
  obtain ⟨j,l,m,x,y,z,jl,jm,lm⟩ := three_at g i
  rw [amount_at g x y z jl jm lm]
  exact (small _).add ((small _).add (small _))

theorem route_holes (g : Geometry K) :
    (∃ k, Routed K a f k) ↔ Balanced (tracks K f a) (amount K (holes a f)) := by
  have b : Boundary K (holes a f) (amount K (holes a f)) :=
    fun _ _ _ _ ij ik il jk jl kl => (amount_at g ij ik il jk jl kl).symm
  constructor
  · rintro ⟨k,w,_,z⟩
    apply balance g _ w
    have eq : holes a f + (holes a f + k) = k := by
      rw [← add_assoc,show holes a f + holes a f = 0 from funext fun _ => ink_twice _,zero_add]
    simpa only [eq,add_zero] using b.add z
  intro s
  obtain ⟨k,d,w,t⟩ := route_bits g (F := tracks K f a) (fun _ _ h => h.1) s
  have eq : ∀ r : V → Ink, r + r = 0 := fun _ => funext fun _ => ink_twice _
  exact ⟨k,w,t a (bits g a f),by simpa only [eq] using b.add d⟩

omit [DecidableEq V] in
theorem colour (g : Geometry K) (c : Boundary K f 0) (nz : a ≠ 0)
    (t : Routed K a f k) : TaitColorable K := by
  classical
  have b : Boundary K (f + (holes a f + k)) 0 := by simpa only [zero_add] using c.add t.2.2
  apply (exists_taitEdgeColoring_iff_exists_nowhereZeroFlow_of_degree_eq_three
    (fun i => (degree_instance_independent i _ _).trans (g.cubic i))).mpr
  refine ⟨_,graph_boundary g b,?_⟩
  rintro ⟨⟨i,j⟩,e⟩
  exact filled nz t (show K.Adj i j from e)

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase
