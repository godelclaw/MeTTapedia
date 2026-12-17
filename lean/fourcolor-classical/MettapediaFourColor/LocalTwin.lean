import MettapediaFourColor.LocalForkPass

/-!
# Six edits in at most two small balls

A matching with at most two exceptions supplies the centres. Each
exception meets at most two conflicting edges. For a stable field on
one side of a pass this covers the other side after arbitrary cooling.
-/
namespace FourColor.Augment.Local
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} {G : SimpleGraph V} {s t : V → F2} {x y : V}

def Twin (G : SimpleGraph V) : Region V := fun E =>
  E.card ≤ 6 ∧ ∃ C : Finset V, C.card ≤ 2 ∧
  ∀ i j, s(i,j) ∈ E → ∃ z ∈ C, G.dist z i ≤ 2 ∧ G.dist z j ≤ 2

theorem twin_unit (i j : V) (e : G.Adj i j) : Twin G {s(i,j)} := by
  refine ⟨by simp,{i},by simp,?_⟩
  have v := (dist_eq_one_iff_adj.mpr e).le
  intro b c h
  rcases Sym2.eq_iff.mp (Finset.mem_singleton.mp h) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    refine ⟨_,Finset.mem_singleton_self _,?_,?_⟩ <;> first | simp | omega

theorem twin_of_fits {R : V → V → Prop} (fit : Fits (Width 6) R)
    {C : Finset V} (small : C.card ≤ 2)
    (centres : ∀ i j, R i j → ∃ z ∈ C, G.dist z i ≤ 2 ∧ G.dist z j ≤ 2) :
    Fits (Twin G) R := by
  obtain ⟨E,k,h⟩ := fit
  let D := E.filter fun d => ∃ i j, R i j ∧ s(i,j) = d
  refine ⟨D,⟨(Finset.card_filter_le _ _).trans k,C,small,?_⟩,
    fun i j r => Finset.mem_filter.mpr ⟨h i j r,i,j,r,rfl⟩⟩
  intro i j m
  obtain ⟨u,v,r,e⟩ := (Finset.mem_filter.mp m).2
  obtain ⟨z,a,b,c⟩ := centres _ _ r
  rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨_,a,b,c⟩
  · exact ⟨_,a,c,b⟩

variable [Fintype V] [DecidableRel G.Adj]

theorem twin_conflict (g : Geometry G) (a : Good G s)
    {E : Finset (Sym2 V)} (k : E.card ≤ 2) (exc : Exceptions (req G s) E G t) :
    Fits (Twin G) (Clash (req G s) (req G t)) := by
  have trivial : Exceptions (req G s) ∅ G s := fun _ _ h => .inl h
  obtain ⟨D,l,h⟩ := close_fields a trivial exc
  have pick (d : Sym2 V) : ∃ c : V, ∀ i j, s(i,j) = d → i = c ∨ j = c := by
    induction d using Sym2.inductionOn with
    | _ i j =>
      refine ⟨i,fun u v e => ?_⟩
      exact (Sym2.eq_iff.mp e).imp And.left And.right
  choose c hc using pick
  let C := E.image c
  have six : Width 6 D := by
    unfold Width at *
    simp only [Finset.card_empty] at l
    omega
  apply twin_of_fits ⟨D,six,h⟩ (Finset.card_image_le.trans k : C.card ≤ 2)
  have anchor {i j : V} (r : (req G t).Adj i j) (d : ¬(req G s).Adj i j) :
      ∃ z ∈ C, G.dist z i ≤ 1 ∧ G.dist z j ≤ 1 := by
    have e := (exc _ _ r).resolve_left d
    refine ⟨_,Finset.mem_image_of_mem c e,?_⟩
    rcases hc _ i j rfl with m|m
    · rw [← m]
      exact ⟨by simp,(dist_eq_one_iff_adj.mpr r.1).le⟩
    · rw [← m]
      exact ⟨(dist_eq_one_iff_adj.mpr r.1.symm).le,by simp⟩
  have hit {i j u : V} (r : (req G s).Adj i j) (p : (req G t).Adj i u) (n : u ≠ j) :
      ∃ z ∈ C, G.dist z i ≤ 2 ∧ G.dist z j ≤ 2 := by
    obtain ⟨z,m,i',_⟩ := anchor p (fun v => n (a.unique v r))
    have w := g.conn.dist_triangle (u := z) (v := i) (w := j)
    rw [dist_eq_one_iff_adj.mpr r.1] at w
    exact ⟨_,m,by omega,by omega⟩
  rintro i j (⟨p,(⟨u,r,n⟩|⟨u,r,n⟩)⟩|⟨p,r⟩)
  · exact hit p r n
  · obtain ⟨z,m,l',k'⟩ := hit p.symm r n
    exact ⟨_,m,k',l'⟩
  · have d : ¬(req G s).Adj i j := fun v => exclude (base a) r v
    obtain ⟨z,m,i',j'⟩ := anchor p d
    exact ⟨_,m,by omega,by omega⟩

theorem twin_release {u : V} (g : Geometry G) (l : Good G s) (v : Field G)
    (e : (req G s).Adj x u) (trail : Cool G (turn s x) v.val) :
    Fits (Twin G) (Clash (req G s) (req G v.val)) := by
  let E := ((G.neighborFinset x).erase u).image fun i => s(x,i)
  have k : E.card ≤ 2 := by
    apply Finset.card_image_le.trans
    have d := Finset.card_erase_add_one ((G.mem_neighborFinset x u).mpr e.1)
    rw [card_neighborFinset_eq_degree,g.cubic] at d
    omega
  have exc : Exceptions (req G s) E G (turn s x) := by
    have touch {i : V} (m : (req G (turn s x)).Adj x i) : s(x,i) ∈ E :=
      Finset.mem_image_of_mem _ (Finset.mem_erase.mpr
        ⟨fun d => remove e (d ▸ m),(G.mem_neighborFinset _ _).mpr m.1⟩)
    intro i j b
    by_cases w : i = x
    · subst i; exact .inr (touch b)
    by_cases z : j = x
    · subst j; exact .inr (by rw [Sym2.eq_swap]; exact touch b.symm)
    exact .inl ((remote w z).mp b)
  obtain ⟨F,u',d⟩ := cool_hold g l exc trail
  exact twin_conflict g l (u'.trans k) d

end
end FourColor.Augment.Local
