import MettapediaFourColor.LocalTwin

/-!
# A single star when both sides can cool

The two resolved fields differ precisely on the centre and its three
neighbours. Every changed edge crosses the boundary of this set, which
has at most six edges in a ball of radius two.
-/
namespace FourColor.Augment.Local
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {s t : V → F2} {x y b z : V}

theorem star_boundary (g : Geometry G)
    (flip : ∀ i, i = x ∨ G.Adj x i → t i = s i + 1)
    (same : ∀ i, i ≠ x → ¬G.Adj x i → t i = s i) :
    Fits (fun E => Width 6 E ∧ Radius G 2 E) (Change (req G s) (req G t)) := by
  let row (i : V) := ((G.neighborFinset i).erase x).image (fun j => s(i,j))
  let D := (G.neighborFinset x).biUnion row
  have inside {i j : V} (u : G.Adj x i) (e : G.Adj i j) (ne : j ≠ x) :
      s(i,j) ∈ D := Finset.mem_biUnion.mpr
    ⟨i,(G.mem_neighborFinset _ _).mpr u,
      Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨ne,(G.mem_neighborFinset _ _).mpr e⟩)⟩
  refine ⟨D,⟨?_,x,?_⟩,?_⟩
  · have r (i : V) (m : i ∈ G.neighborFinset x) : (row i).card ≤ 2 := by
      have u := ((G.mem_neighborFinset _ _).mp m).symm
      have d := Finset.card_erase_add_one ((G.mem_neighborFinset _ _).mpr u)
      rw [card_neighborFinset_eq_degree,g.cubic] at d
      exact Finset.card_image_le.trans (by omega)
    change D.card ≤ 6
    apply Finset.card_biUnion_le.trans
    exact (Finset.sum_le_sum r).trans (by simp [g.cubic])
  · intro i j k
    obtain ⟨l,m,w⟩ := Finset.mem_biUnion.mp k
    obtain ⟨d,a,v⟩ := Finset.mem_image.mp w
    have r := (dist_eq_one_iff_adj.mpr ((G.mem_neighborFinset _ _).mp m)).le
    have h := dist_eq_one_iff_adj.mpr ((G.mem_neighborFinset _ _).mp (Finset.mem_erase.mp a).2)
    have z' := g.conn.dist_triangle (u := x) (v := l) (w := d)
    rcases Sym2.eq_iff.mp v with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> constructor <;> omega
  · intro i j c
    have e : G.Adj i j := c.elim (fun h => h.1.1) (fun h => h.1.1)
    have no : ¬ (s i = s j ↔ t i = t j) := by
      rintro h
      rcases c with ⟨k,d⟩|⟨k,d⟩
      · exact d ⟨e,h.mp k.2⟩
      · exact d ⟨e,h.mpr k.2⟩
    have reject (m : i = x ∨ G.Adj x i) (l : j = x ∨ G.Adj x j) : False :=
      no (by rw [flip i m,flip j l,add_left_inj])
    have u : i ≠ x := fun w => reject (.inl w) (.inr (w ▸ e))
    have v : j ≠ x := fun w => reject (.inr (w ▸ e.symm)) (.inl w)
    by_cases h : G.Adj x i
    · exact inside h e v
    by_cases k : G.Adj x j
    · rw [Sym2.eq_swap]; exact inside k e.symm u
    exact (no (by rw [same i u h,same j v k])).elim

variable {n : ℕ} {a : Labels G n}

theorem Pass.star (g : Geometry G) (h : Pass a s t x y) (d : Hot G s b)
    (r : Hot G t z) (u : G.Adj x b) :
    Fits (fun E => Width 6 E ∧ Radius G 2 E)
      (Change (req G (turn s b)) (req G (turn t z))) := by
  have xy := h.adjacent g
  have xz := h.same_hub g d u r
  have yb : y ≠ b := fun k => h.block g (k.symm ▸ d)
  have yz : y ≠ z := fun k => h.rev.cold g (k.symm ▸ r)
  have bz := h.separate g d r
  obtain ⟨m,mb,mz,w⟩ := last_neighbor g u xz bz
  have ym := ((w y).mp xy).resolve_left yb
  have f := ym.resolve_right yz
  subst m
  have eq : t = turn (turn s x) y := by rw [h.mid,twice]
  rw [eq]
  apply star_boundary (x := x) g
  · intro i m
    rcases m with e|e
    · subst i; simp [turn,xy.ne,u.ne,xz.ne]
    rcases (w i).mp e with e|e|e
    · subst i
      have l : ∀ q : F2, q = q + 1 + 1 := by decide
      simpa [turn,bz,yb.symm,u.ne.symm] using l (s b)
    · subst i; simp [turn,yz,yb,xy.ne.symm]
    · subst i; simp [turn,bz.symm,yz.symm,xz.ne.symm]
  · intro i u' v'
    rw [w,not_or,not_or] at v'
    simp [turn,u',v'.1,v'.2.1,v'.2.2]

end
end FourColor.Augment.Local
