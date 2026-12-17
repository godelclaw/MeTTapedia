import MettapediaFourColor.LocalMaximum

/-! # A strict opening within four edges of each free vertex of a maximum cut -/

namespace FourColor.Augment.Local
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {p : V → F2} {c x y a : V}

theorem arms (g : Geometry G) (l : G.Adj c x) :
    ∃ b d, G.Adj c b ∧ G.Adj c d ∧ x ≠ b ∧ x ≠ d ∧ b ≠ d := by
  obtain ⟨i,j,k,ij,ik,jk,e⟩ := Finset.card_eq_three.mp
    ((G.card_neighborFinset_eq_degree c).trans (g.cubic c))
  have adj (u : V) : G.Adj c u ↔ u = i ∨ u = j ∨ u = k := by
    rw [← mem_neighborFinset,e]
    simp
  have l1 := (adj i).mpr (.inl rfl)
  have l2 := (adj j).mpr (.inr (.inl rfl))
  have l3 := (adj k).mpr (.inr (.inr rfl))
  rcases (adj x).mp l with rfl|rfl|rfl
  · exact ⟨_,_,l2,l3,ij,ik,jk⟩
  · exact ⟨_,_,l1,l3,ij.symm,jk,ik⟩
  exact ⟨_,_,l1,l2,ik.symm,jk.symm,ij⟩

/-- At an isolated free vertex all three arms end at free tips.
Otherwise turning the centre, one arm and its tip and the other
two arms would replace a cost of three by four repayments. -/
theorem Peak.tips (g : Geometry G) (h : Peak G p) (f : Free (req G p) c)
    (iso : ∀ i, G.Adj c i → ¬Free (req G p) i)
    (cx : G.Adj c x) (m : (req G p).Adj x y)
    (xa : G.Adj x a) (n : a ≠ y) : Free (req G p) a := by
  intro t at'
  have ac : a ≠ c := fun k => f _ (k ▸ at')
  have tc : t ≠ c := fun k => f _ (k ▸ at'.symm)
  obtain ⟨b,d,cb,cd,xb,xd,bd⟩ := arms g cx
  have all {i} (e : G.Adj c i) : Hot G (turn p c) i := by
    obtain ⟨j,l⟩ := not_forall_not.mp (iso i e)
    exact enter_hot e (fun r => f i ⟨e,r⟩) l
  have active {i} (e : G.Adj c i) (k : x ≠ i) : Hot G (turn (turn (turn p c) x) a) i := by
    have z := elsewhere (fun u => g.triangle cx u e.symm) k.symm (all e)
    exact elsewhere (fun u => k (g.square cx xa u e.symm ac.symm))
      (fun r => g.triangle cx xa (r ▸ e.symm)) z
  have diff : turn p c x ≠ turn p c a := by
    rw [turn_off p cx.ne.symm,turn_off p ac]
    exact fun eq => n ((Peak.stable g h).unique ⟨xa,eq⟩ m)
  have l1 := initial_cost g p c
  have l2 := drop g (all cx)
  have l3 := drop g (enter_hot xa diff ((remote ac tc).mpr at'))
  have l4 := drop g (active cb xb)
  have l5 := drop g (elsewhere (fun e => g.triangle cb e cd.symm) bd.symm (active cd xd))
  have l6 := h (turn (turn (turn (turn (turn p c) x) a) b) d)
  omega

theorem next_dist (g : Geometry G) {k : ℕ} (a : G.dist c x ≤ k) (e : G.Adj x y) :
    G.dist c y ≤ k + 1 := by
  have b := g.conn.dist_triangle (u := c) (v := x) (w := y)
  rw [dist_eq_one_iff_adj.mpr e] at b
  omega

def Opening (G M : SimpleGraph V) (c : V) :=
  (∃ i j, G.dist c i ≤ 3 ∧ Free M i ∧ Free M j ∧ G.Adj i j) ∨
    Nonempty (Star G M c (Fin 3))

theorem Peak.opening (g : Geometry G) (h : Peak G p) (f : Free (req G p) c) :
    Opening G (req G p) c := by
  unfold Opening
  by_cases hit : ∃ i j, G.dist c i ≤ 3 ∧ Free (req G p) i ∧ Free (req G p) j ∧ G.Adj i j
  · exact .inl hit
  have far {i} (k : G.dist c i ≤ 3) (fi : Free (req G p) i) :
      ∀ j, G.Adj i j → ¬Free (req G p) j :=
    fun j a z => hit ⟨i,j,k,fi,z,a⟩
  have atC := far (by simp) f
  refine .inr (star_of_clear g (base (Peak.stable g h)) c f ?_
    (fun ⟨i,e,d⟩ => atC i e d))
  intro i j e m
  obtain ⟨z,k,l⟩ := Peak.exit g h m.symm
  have reach : G.dist c z ≤ 3 :=
    next_dist g (next_dist g (dist_eq_one_iff_adj.mpr e).le m.1) k
  exact ⟨fun _ => Peak.tips g h f atC e m,
    fun _ => Peak.tips g h l (far reach l) k.symm m.symm⟩

theorem Peak.progress (g : Geometry G) (h : Peak G p) (f : Free (req G p) c) :
    ∃ N r, State G N r ∧ rank N < rank (req G p) := by
  have s := base (Peak.stable g h)
  rcases Peak.opening g h f with ⟨i,j,_,a,b,e⟩|star
  · obtain ⟨N,m,k⟩ := adjacent s a b e
    exact ⟨N,p,k,descent m.keep m.gain⟩
  obtain ⟨star⟩ := star
  exact star.reduce s (fun i => (star.old i).2)

end
end FourColor.Augment.Local
