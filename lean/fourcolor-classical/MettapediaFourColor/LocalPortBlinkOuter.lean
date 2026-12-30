import MettapediaFourColor.LocalPortBlinkFair
import MettapediaFourColor.LocalPortMomentRim
import MettapediaFourColor.LocalPortExchangeJoin

/-!
# The hexavalent application and the paths forced by a lock
-/
namespace FourColor.Augment.Local.Port.Vertex.Tally.Blink
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open Port.Dual Binary.Restore
variable {W : Type} {G : SimpleGraph W} {x y u v : W} {p q : W → Ink}
  {a b c d t : Ink} {z : Fin 5 → W} {S : Finset (W → Ink)} {i : Fin 5}
variable {n : ℕ} {r : W → Ink}
variable {w : Fin 5 → W}
open Port.Dual.Moment
variable [G.LocallyFinite] {R : Data G} {h : W} {b6 : Fin 6 → W}

omit [G.LocallyFinite] in
theorem faulty (d : Defect G x y p) : Fault G x y p := by
  refine ⟨d.outside (I := (· = x)) rfl (fun _ _ => rfl),?_,d.1⟩
  rintro i j ⟨a,b,c⟩ e
  rcases d.2 c e with ⟨_,rfl⟩|⟨rfl,_⟩
  · exact b rfl
  · exact a rfl

theorem disk (geo : WheelGeometricDomain.Data R) (row : RimAt R x z)
    (cut : ∀ {i} {v : Fin 5 → W}, RimAt R i v → Divides (holeAt G i) v) :
    Disk G x z := by
  refine ⟨⟨row.spoke,row.edge geo.triangular,fun _ e => row.covers e⟩,?_,?_⟩
  · intro i j e
    rcases geo.triangle_facial _ _ _ (row.spoke i) e (row.spoke j).symm with a|a
    · obtain ⟨l,s,t⟩ := row.account a
      rw [← row.dist s]
      exact .inr (row.dist t).symm
    · obtain ⟨l,s,t⟩ := row.account a
      rw [← row.dist s]
      exact .inl (row.dist t).symm
  · intro j
    apply cut
    have e : start z j = fun i => z (i + j) := by funext l; unfold start; rw [add_comm]
    rw [e]
    exact row.add j

/-- At a hexavalent hub with row x y j k l m, the sites l and k are
third corners over rim edges at x and y, respectively. -/
theorem six (tri : Triangular R) (row : RimAt R h b6)
    (a : Disk G (b6 0) z) (b : Disk G (b6 1) w) :
    Across G (b6 0) (b6 1) (b6 4) (b6 3) z w := by
  have E := row.edge tri
  have s (i j : Fin 6) (ne : i ≠ j) := row.dist.ne ne
  exact ⟨a,b,E 0,
    ⟨h,b6 5,(row.spoke _).ne,s 5 1 (by decide),(row.spoke 0).symm,(E 5).symm,
      row.spoke 5,(row.spoke 4).symm,E 4,s 4 0 (by decide)⟩,
    ⟨h,b6 2,(row.spoke _).ne,s 2 0 (by decide),(row.spoke 1).symm,E 1,
      row.spoke 2,(row.spoke 3).symm,(E 2).symm,s 3 1 (by decide)⟩,
    (E 3).symm⟩

variable [Finite W]

theorem supplied (geo : WheelGeometricDomain.Data R)
    (cut : ∀ {i} {v : Fin 5 → W}, RimAt R i v → Divides (holeAt G i) v)
    (a : Touch G x y) : (∃ z, Disk G x z) ∧ (∃ w, Disk G y w) := by
  obtain ⟨z,f,_⟩ := RimAt.around geo a.2.1 a.1
  obtain ⟨w,g,_⟩ := RimAt.around geo a.2.2 a.1.symm
  exact ⟨⟨_,disk geo f cut⟩,_,disk geo g cut⟩

theorem six_escape (geo : WheelGeometricDomain.Data R)
    (cut : ∀ {i} {v : Fin 5 → W}, RimAt R i v → Divides (holeAt G i) v)
    (row : RimAt R h b6) (a : G.degree (b6 0) = 5) (b : G.degree (b6 1) = 5)
    (d : Defect G (b6 0) (b6 1) p) (e : p (b6 3) ≠ p (b6 0)) (f : p (b6 4) ≠ p (b6 0)) :
    ∃ q, Vertex.Route (away2 G (b6 0) (b6 1)) p q ∧ Vertex.Proper G q := by
  obtain ⟨⟨_,l⟩,_,r⟩ := supplied geo cut ⟨row.edge geo.triangular 0,a,b⟩
  exact escape (six geo.triangular row l r) (faulty d) f e

omit [G.LocallyFinite] in
section

/-! ## Where a component through a marked tip must go -/

theorem switch_marker (cl : Moment.Closed (away2 G x y) S)
    (hp : p ∈ defect G x y S) (a : Ink) (u : W) :
    Vertex.flip G p a u ∈ defect G x y S := by
  let T := (chains G p a).Reachable u
  have tight : Vertex.Exchange.Sealed G p T a :=
    fun i j e s t eq => t (s.trans (Adj.reachable
      (show (chains G p a).Adj i j from ⟨e,eq⟩)))
  have L : Vertex.Exchange.Sealed (holeAt G x) p T a := fun _ _ z => tight z.2.2
  have R : Vertex.Exchange.Sealed (holeAt G y) p T a := fun _ _ z => tight z.2.2
  obtain ⟨m,r,l⟩ := member_defect.mp hp
  exact member_defect.mpr ⟨along cl m (common (pair_left G x y) r (L.plan r).route),
    L.proper r,R.proper l⟩

/-- In a locked class put a mark on the tip carrying the common colour.
In every nonzero direction except the one along the outer edge, the
component through that tip contains both ends of the defect. -/
theorem DualTurn.paths (h : DualTurn G x y S) (cl : Moment.Closed (away2 G x y) S)
    (hp : p ∈ defect G x y S) (m : View G x y u) (n : View G x y v)
    (edge : G.Adj u v) (mark : p u = p x) (nz : a ≠ 0) (skip : p u + p v ≠ a) :
    (chains G p a).Reachable u x ∧ (chains G p a).Reachable u y := by
  have diff := (h.alternate m n edge hp).mp mark
  have pv : p v ≠ p u + a := by
    intro k
    apply skip
    rw [k,← add_assoc,(ink_zero _ _).mpr rfl,zero_add]
  have far : ¬ (chains G p a).Reachable u v := fun f =>
    pv ((Vertex.two_colours f).resolve_left (mark.symm ▸ diff))
  have p' := switch_marker cl hp a u
  have touch := (h.alternate m n edge p').mpr
  have root : Vertex.flip G p a u u = p x + a := by
    rw [Vertex.flip,ite_eq_left Reachable.rfl,mark]
  have tip : Vertex.flip G p a u v = p v := ite_eq_right far
  have ne : p x + a ≠ p x := fun e => nz (add_left_cancel (e.trans (add_zero _).symm))
  have l : (chains G p a).Reachable u x := by
    by_contra no
    have d : Vertex.flip G p a u x = p x := ite_eq_right no
    rw [root,tip,d] at touch
    exact ne (touch diff)
  refine ⟨l,?_⟩
  by_contra no
  have e := same_name h.no p'
  rw [Vertex.flip,Vertex.flip,ite_eq_left l,ite_eq_right no,← same_name h.no hp] at e
  exact ne e

/-! ## The two-colour paths forced at every visible exterior edge -/

open Port.Dual.Moment

/-- This condition is evaluated on one assignment. It records both
the marked end and the actual two-colour paths from that very end. -/
def Pins (G : SimpleGraph W) (x y : W) (p : W → Ink) :=
  ∀ u v, View G x y u → View G x y v → G.Adj u v →
    (p u = p x ↔ p v ≠ p x) ∧
    (p u = p x → ∀ a : Ink, a ≠ 0 → p u + p v ≠ a →
      (chains G p a).Reachable u x ∧ (chains G p a).Reachable u y)

theorem DualTurn.pins (h : DualTurn G x y S) (cl : Moment.Closed (away2 G x y) S)
    (hp : p ∈ defect G x y S) : Pins G x y p :=
  fun _ _ i j e => ⟨h.alternate i j e hp,fun m _ nz f => h.paths cl hp i j e m nz f⟩

theorem locked (xy : G.Adj x y) (l : Disk G x z) (r : Disk G y w)
    (d : Defect G x y p) :
    (∃ q, Vertex.Route (away2 G x y) p q ∧ Vertex.Proper G q) ∨ Pins G x y p := by
  let := Fintype.ofFinite W
  refine or_iff_not_imp_left.mpr fun no => ?_
  have h := faulty d
  have ok : Vertex.Proper (away2 G x y) p := fun _ _ e => h.left (pair_left G x y e)
  have cl : Moment.Closed (away2 G x y) (Binary.reach (away2 G x y) p) :=
    ⟨fun _ h => Vertex.route_proper ok (Binary.member.mp h),
      fun _ h _ s => Binary.member.mpr ((Binary.member.mp h).tail s)⟩
  have t := dual xy l r cl fun q a b => no ⟨q,Binary.member.mp a,b⟩
  exact t.pins cl (member_defect.mpr ⟨Binary.member.mpr .refl,h.left,h.right⟩)

end

end
end FourColor.Augment.Local.Port.Vertex.Tally.Blink
