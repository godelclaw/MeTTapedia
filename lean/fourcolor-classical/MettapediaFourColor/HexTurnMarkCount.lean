import MettapediaFourColor.HexTurnOutsideCount

/-!
# Eight darts at each marked site
-/
namespace FourColor.HexTurn.Net
open SimpleGraph Finset Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

variable {V : Type} {G : SimpleGraph V} {D : V → Prop} {l : V → F2}

abbrev Site (D : V → Prop) := {v // D v}

def outThree (p : Panels G D) (t : Marks (Face G D)) : Fin 3 → V :=
  ![p.one t.1 t.2,p.two t.1 (step t.2),p.two t.1 (step (step t.2))]

variable (p : Panels G D)

theorem Panels.outside_three (link : ∀ x, Link G x) (t : Marks (Face G D)) :
    Function.Injective (outThree p t) ∧
    ∀ q, G.Adj (p.equiv t).val (outThree p t q) ∧ ¬ D (outThree p t q) := by
  let h := p.read t.1 t.2
  obtain ⟨aj,ak,d⟩ := h.flanks (link _)
  constructor
  · apply inject_three
    intro k
    fin_cases k
    · exact aj.ne
    · exact d
    exact ak.ne.symm
  intro q
  fin_cases q
  · exact ⟨h.first.adj.2.2.1,h.first.one⟩
  · exact ⟨h.first.adj.2.2.2.1,h.first.north⟩
  exact ⟨h.first.adj.2.2.2.2,h.first.south⟩

abbrev Leaving (G : SimpleGraph V) (D : V → Prop) :=
  {e : G.Dart // D e.fst}

abbrev Arriving (G : SimpleGraph V) (D : V → Prop) :=
  {e : G.Dart // ¬ D e.fst ∧ D e.snd}

theorem leaving [G.LocallyFinite] (deg : ∀ x, D x → G.degree x = 5) :
    Nonempty (Site D × Fin 5 ↪ Leaving G D) := by
  classical
  let f (x : Site D) := Fintype.equivOfCardEq
    (show Fintype.card (Fin 5) = Fintype.card (G.neighborFinset x.val) by
      simp [deg x.val x.property])
  have adj (x : Site D) (q : Fin 5) : G.Adj x.val (f x q).val :=
    (mem_neighborFinset _ _ _).mp (f x q).property
  refine ⟨fun t => ⟨⟨(t.1.val,(f t.1 t.2).val),adj _ _⟩,t.1.property⟩,?_⟩
  rintro ⟨x,i⟩ ⟨y,j⟩ eq
  have E : x = y := Subtype.ext (congrArg (fun e : Leaving G D => e.val.fst) eq)
  subst y
  exact Prod.ext rfl ((f x).injective (Subtype.ext
    (congrArg (fun e : Leaving G D => e.val.snd) eq)))

include p in
theorem Panels.arriving (link : ∀ x, Link G x) :
    Nonempty (Marks (Face G D) × Fin 3 ↪ Arriving G D) := by
  let d (e : Marks (Face G D) × Fin 3) : G.Dart :=
    ⟨(outThree p e.1 e.2,(p.equiv e.1).val),((p.outside_three link _).2 _).1.symm⟩
  refine ⟨fun e => ⟨d e,((p.outside_three link _).2 _).2,(p.equiv _).property⟩,?_⟩
  rintro ⟨t,i⟩ ⟨u,j⟩ eq
  have E : t = u := p.equiv.injective (Subtype.ext
    (congrArg (fun e : Arriving G D => e.val.snd) eq))
  subst u
  exact Prod.ext rfl ((p.outside_three link _).1
    (congrArg (fun e : Arriving G D => e.val.fst) eq))

def collect (G : SimpleGraph V) (D : V → Prop) :
    Leaving G D ⊕ Arriving G D ⊕ U G D ↪ G.Dart where
  toFun := Sum.elim Subtype.val (Sum.elim Subtype.val Subtype.val)
  inj' := by
    rintro (⟨x,d⟩|⟨x,d⟩|⟨x,d⟩) (⟨y,m⟩|⟨y,m⟩|⟨y,m⟩) h <;>
      change x = y at h <;> subst y <;> first | rfl | tauto

end
end FourColor.HexTurn.Net
