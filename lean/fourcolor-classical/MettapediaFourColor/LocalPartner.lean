import MettapediaFourColor.AugmentTait
import MettapediaFourColor.LocalPenta

/-!
# Perfect matchings with one common edge

Two disjoint perfect matchings give a Tait colouring. One shared edge
instead gives a conserved flow with that edge as its only zero. The
two remaining arms at either end have the same colour, even across ends.
Conversely an equal-arm flow gives two such perfect matchings.
-/
namespace FourColor.Augment.Local
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048
attribute [local instance] Classical.propDecidable
variable {V : Type} {G F H : SimpleGraph V} {x y i j : V} {f : Sym2 V → Ink}
  {a b c : Ink}

def inkOff (F : SimpleGraph V) (a : Ink) (e : Sym2 V) : Ink :=
  if e ∈ F.edgeSet then 0 else a

def duet (F H : SimpleGraph V) : Sym2 V → Ink :=
  inkOff F (1,0) + inkOff H (0,1)

theorem duet_read (F H : SimpleGraph V) (i j) :
    duet F H s(i,j) = (if F.Adj i j then 0 else 1, if H.Adj i j then 0 else 1) := by
  simp only [duet,Pi.add_apply,inkOff,mem_edgeSet]
  split <;> split <;> rfl

theorem duet_zero (F H : SimpleGraph V) (i j) :
    duet F H s(i,j) = 0 ↔ F.Adj i j ∧ H.Adj i j := by
  rw [duet_read]
  split <;> split <;> simp_all [Prod.ext_iff]


structure Partner (G F H : SimpleGraph V) (x y : V) : Prop where
  first : Full G F
  second : Full G H
  edge : G.Adj x y
  shared : ∀ i j, F.Adj i j ∧ H.Adj i j ↔ s(i,j) = s(x,y)

theorem Partner.symm (p : Partner G F H x y) : Partner G H F x y :=
  ⟨p.second,p.first,p.edge,fun i j => and_comm.trans (p.shared i j)⟩

theorem Partner.rev (p : Partner G F H x y) : Partner G F H y x :=
  ⟨p.first,p.second,p.edge.symm,fun i j => by rw [Sym2.eq_swap (a := y),p.shared]⟩

theorem Partner.mark (p : Partner G F H x y) : F.Adj x y ∧ H.Adj x y :=
  (p.shared _ _).mpr rfl

theorem Partner.arm (p : Partner G F H x y) (i : V) (n : i ≠ y) :
    duet F H s(x,i) = (1,1) := by
  rw [duet_read,ite_eq_right (show ¬F.Adj x i from fun e => n (p.first.unique e p.mark.1)),
    ite_eq_right (show ¬ H.Adj x i from fun e => n (p.second.unique e p.mark.2))]

theorem Partner.first_track (p : Partner G F H x y) :
    inkPair G (duet F H) (0,1) = F := by
  ext i j
  change G.Adj i j ∧ (_ ∨ _) ↔ _
  rw [duet_read]
  by_cases k : F.Adj i j
  · simp only [ite_eq_left k]
    split <;> simp [k,p.first.sub k]
  rw [ite_eq_right k]
  simp [Prod.ext_iff,k]

variable [Fintype V] [DecidableRel G.Adj]

theorem Full.off (g : Geometry G) (h : Full G F) (a : Ink) :
    Boundary G (inkOff F a) 0 := by
  intro i j k l ij ik il jk jl kl
  obtain ⟨d,r⟩ := h.hit i
  have t (v) : inkOff F a s(i,v) = if v = d then 0 else a := by
    have e : F.Adj i v ↔ v = d := ⟨fun z => h.unique z r,fun z => z.symm ▸ r⟩
    simp only [inkOff,mem_edgeSet,e]
  rw [t,t,t]
  rcases list_three g ij ik il jk jl kl _ (h.sub r) with rfl|rfl|rfl <;>
    simp [jk,jl,kl,jk.symm,jl.symm,kl.symm]

theorem duet_conserved (g : Geometry G) (t : Full G F) (r : Full G H) :
    Boundary G (duet F H) 0 := by
  simpa only [duet,zero_add] using (t.off g (1,0)).add (r.off g (0,1))

theorem duet_finish (g : Geometry G) (t : Full G F) (r : Full G H)
    (b : ∀ i j, F.Adj i j → ¬H.Adj i j) : TaitColorable G := by
  classical
  apply (exists_taitEdgeColoring_iff_exists_nowhereZeroFlow_of_degree_eq_three
    (fun i => (degree_instance_independent i _ _).trans (g.incidentDegree i))).mpr
  refine ⟨_,graph_boundary g (duet_conserved g t r),?_⟩
  rintro ⟨⟨i,j⟩,e⟩ h
  exact ((duet_zero F H i j).mp h).elim (b i j)

theorem Partner.flow (p : Partner G F H x y) (g : Geometry G) :
    EqualArms G x y (duet F H) (1,1) :=
  ⟨⟨p.edge,fun i j _ => (duet_zero ..).trans (p.shared i j),
    duet_conserved g p.first p.second⟩,by decide,fun i _ => p.arm i,fun i _ => p.rev.arm i⟩

theorem EqualArms.full (s : EqualArms G x y f a) (g : Geometry G)
    (nz : b ≠ 0) (ne : b ≠ a) : Full G (inkPair G f b) := by
  apply s.toSingle.full g nz
  rintro i (rfl|rfl) j e
  · by_cases d : j = y
    · subst j
      exact ((s.zero _ _ e).mpr rfl).trans_ne nz.symm
    exact (s.left _ e d).trans_ne ne.symm
  by_cases d : j = x
  · subst j
    exact ((s.rev.zero _ _ e).mpr rfl).trans_ne nz.symm
  exact (s.right _ e d).trans_ne ne.symm

theorem EqualArms.partner (s : EqualArms G x y f a) (g : Geometry G)
    (z : b ≠ 0) (d : b ≠ a) (l : c ≠ 0) (t : c ≠ a) (m : b ≠ c) :
    Partner G (inkPair G f b) (inkPair G f c) x y := by
  refine ⟨s.full g z d,s.full g l t,s.edge,fun i j => ⟨?_,?_⟩⟩
  · rintro ⟨u,v⟩
    apply (s.zero i j u.1).mp
    exact u.2.resolve_right fun h => m (h.symm.trans (v.2.resolve_left (h.trans_ne z)))
  intro e
  have a : G.Adj i j := by
    change s(i,j) ∈ G.edgeSet
    rw [e]; exact s.edge
  have f := (s.zero i j a).mpr e
  exact ⟨⟨a,.inl f⟩,⟨a,.inl f⟩⟩

theorem EqualArms.partners (s : EqualArms G x y f a) (g : Geometry G) :
    ∃ F H, Partner G F H x y := by
  obtain ⟨b,c,z,d,l,t,m⟩ := (show ∀ a : Ink, a ≠ 0 →
    ∃ b c : Ink, b ≠ 0 ∧ b ≠ a ∧ c ≠ 0 ∧ c ≠ a ∧ b ≠ c by decide +kernel) _ s.live
  exact ⟨_,_,s.partner g z d l t m⟩

end
end FourColor.Augment.Local
