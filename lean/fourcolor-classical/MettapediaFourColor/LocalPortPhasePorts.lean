import MettapediaFourColor.LocalPortPhaseTurn

/-!
# An exact return test before the exchange

Cut the old complementary loops at the proposed new matching edges
and reconnect the strands along the old matching edges on the circuits.
Each displaced edge of the second matching marks both its ends.
Only the sum of these marks on each resulting component matters.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Phase
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} {K M N : SimpleGraph V} {a b : Ink} {f h t : Sym2 V → Ink}
  {x y : V}

variable {F H C : SimpleGraph V}

def traceGraph (K F C : SimpleGraph V) := ((K \ F) \ C) ⊔ (F ⊓ C)

theorem Alternates.trace (u : Alternates K F C) :
    traceGraph K F C = K \ exchange F C := by
  ext i j
  have sub : C.Adj i j → K.Adj i j := fun e => u.sub e
  simp only [traceGraph,exchange,sdiff_adj,sup_adj,inf_adj]
  tauto

def pulse (H : SimpleGraph V) (b : Ink) (e : Sym2 V) :=
  if e ∈ H.edgeSet then b else 0

variable [Fintype V] [DecidableRel K.Adj]

theorem endpoints (g : Geometry K) (h : Local.Full K H) (b : Ink) :
    Boundary K (pulse H b) (fun _ => b) := by
  intro i j k l ij ik il jk jl kl
  obtain ⟨u,r⟩ := h.hit i
  have t (v) : pulse H b s(i,v) = if v = u then b else 0 := by
    have e : H.Adj i v ↔ v = u := ⟨fun z => h.unique z r,fun z => z.symm ▸ r⟩
    simp only [pulse,mem_edgeSet,e]
  rw [t,t,t]
  rcases list_three g ij ik il jk jl kl _ (h.sub r) with rfl|rfl|rfl <;>
    simp [jk,jl,kl,jk.symm,jl.symm,kl.symm]

theorem common_iff (g : Geometry K) (m : Local.Full K M) (h : Local.Full K H)
    (na : a ≠ 0) (nb : b ≠ 0) (d : a ≠ b) :
    Ready K M ↔ Balanced (K \ M) (amount K (pulse (M ⊓ H) b)) := by
  have sub : K \ M ≤ K := fun _ _ e => e.1
  have own : Boundary K (pulse (M ⊓ H) b) (amount K (pulse (M ⊓ H) b)) :=
    fun _ _ _ _ ij ik il jk jl kl => (amount_at g ij ik il jk jl kl).symm
  rw [even_complement g m na nb d,← completion g sub (endpoints g h b),← completion g sub own]
  apply exists_congr
  intro l
  apply and_congr_right
  intro _
  have eq {i j} (e : K.Adj i j) (no : ¬(K \ M).Adj i j) :
      pulse (M ⊓ H) b s(i,j) = pulse H b s(i,j) := by
    have t : M.Adj i j := Classical.byContradiction fun ne => no ⟨e,ne⟩
    simp [pulse,t]
  exact ⟨fun r _ _ e no => (r e no).trans (eq e no).symm,
    fun r _ _ e no => (r e no).trans (eq e no)⟩

theorem Alternates.test (u : Alternates K F C) (g : Geometry K)
    (p : Partner K F H x y) (mark : C.Adj x y) :
    Ready K (exchange F C) ↔
      Balanced (traceGraph K F C) (amount K (pulse ((C \ F) ⊓ H) (0, 1))) := by
  have eq : exchange F C ⊓ H = (C \ F) ⊓ H := by
    ext i j
    constructor
    · rintro ⟨q,h⟩
      rcases q with r|r
      · have d := (p.shared i j).mp ⟨r.1,h⟩
        exact (r.2 (show s(i,j) ∈ C.edgeSet from d.symm ▸ (show s(x,y) ∈ C.edgeSet from mark))).elim
      exact ⟨r,h⟩
    exact fun r => ⟨.inr r.1,r.2⟩
  rw [common_iff (a := (1,0)) (b := (0, 1)) g (u.full p.first) p.second
    (by decide) (by decide) (by decide),eq,u.trace]

theorem Alternates.progress (u : Alternates K F C) (g : Geometry K)
    (p : Partner K F H x y) (mark : C.Adj x y)
    (route : Balanced (traceGraph K F C) (amount K (pulse ((C \ F) ⊓ H) (0, 1))))
    {z : V → F2} {D : Finset V} (state : Narrow K z D) :
    ∃ t, Better K z t := by
  obtain ⟨m,_,n,off⟩ := (u.test g p mark).mpr route
  exact gain_of_tait g state (duet_finish g m n off)

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase
