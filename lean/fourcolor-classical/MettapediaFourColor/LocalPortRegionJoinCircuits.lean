import MettapediaFourColor.LocalPortRegionInsert

/-!
# Two ways to close the same four ends

Cut ab and cd. If b and c still communicate, their path becomes a
circuit when we add bc. Otherwise all four ends join one circuit.
It suffices to test the order of the b-c path when present and the
orders of all the untouched circuits.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Splice
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] {K : SimpleGraph V}
  {Z L M : SimpleGraph V} {x y a b c d : V}
variable {w : Fin 6 ↪ V}

omit [Fintype V] in
theorem new_edge {a' b' : Fin 6} (e : add.Adj a' b') :
    (join Z w).Adj (w a') (w b') :=
  .inr ((map_adj _ _ _ _).mpr ⟨_,_,e,rfl,rfl⟩)

theorem Opening.middle (o : Opening K Z w)
    (sep : ¬ (join Z w).Reachable (w 0) (w 2)) : (paths Z w).Reachable (w 2) (w 3) := by
  let L := join Z w
  have xa : L.Adj (w 0) (w 1) := new_edge (by decide)
  have bc : L.Adj (w 2) (w 3) := new_edge (by decide)
  have dy : L.Adj (w 4) (w 5) := new_edge (by decide)
  have yx : L.Adj (w 5) (w 0) := new_edge (by decide)
  have xd := yx.symm.reachable.trans dy.symm.reachable
  apply Cap.detour (fun v => (degree_instance_independent v _ _).trans (o.two v)) bc
  intro u v path e diff
  rcases e with e|e
  · exact e
  obtain ⟨k,l,⟨_,t⟩,rfl,rfl⟩ := (map_adj _ _ _ _).mp e
  rcases t with ((⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)|
    (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩))
  · exact (sep path.symm).elim
  · exact (diff rfl).elim
  · exact (sep (xd.trans path.symm)).elim
  · exact (sep (yx.symm.reachable.trans path.symm)).elim
  · exact (sep (xa.reachable.trans path.symm)).elim
  · exact (diff (Sym2.eq_swap)).elim
  · exact (sep (yx.symm.reachable.trans path.symm)).elim
  · exact (sep path.symm).elim

theorem Opening.isolated (o : Opening K Z w)
    (j : Fin 6) (p : j = 0 ∨ j = 5) : ¬ (paths Z w).Reachable (w 2) (w j) := by
  intro r
  have n : w 2 ≠ w j := w.injective.ne (by rcases p with rfl|rfl <;> decide)
  have zero : Z.degree (w j) = 0 := by
    rcases p with rfl|rfl <;> simp [o.deg]
  have z := r.mono (show paths Z w ≤ Z from fun _ _ e => e.1)
  rw [reachable_iff_reflTransGen] at z
  rcases Relation.ReflTransGen.cases_tail z with h|⟨u,_,e⟩
  · exact n h.symm
  have pos := (Z.degree_pos_iff_exists_adj _).mpr ⟨u,e.symm⟩
  exact (Nat.lt_irrefl _ (zero ▸ pos : 0 < 0))

theorem Opening.path_eq (o : Opening K Z w)
    (p : (paths Z w).Reachable (w 2) (w 3)) :
    (join Z w).Reachable (w 2) = (paths Z w).Reachable (w 2) := by
  funext v
  apply propext
  refine ⟨?_,fun h => h.mono (show paths Z w ≤ join Z w from le_sup_left)⟩
  rw [reachable_iff_reflTransGen]
  intro path
  induction path with
  | refl => exact .refl _
  | @tail a b _ e ih =>
    rcases e with e|e
    · exact ih.trans (Adj.reachable (G := paths Z w) e)
    obtain ⟨k,l,⟨_,t⟩,rfl,rfl⟩ := (map_adj _ _ _ _).mp e
    rcases t with ((⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)|
      (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩))
    · exact (o.isolated _ (.inl rfl) ih).elim
    · exact p
    · exact (o.leaves p _ (.inr rfl) ih).elim
    · exact (o.isolated _ (.inr rfl) ih).elim
    · exact (o.leaves p _ (.inl rfl) ih).elim
    · exact .refl _
    · exact (o.isolated _ (.inr rfl) ih).elim
    · exact (o.isolated _ (.inl rfl) ih).elim

omit [Fintype V] in
theorem hit (p : ¬ (join Z w).Reachable (w 0) x) (q : ¬ (join Z w).Reachable (w 2) x)
    (i : Fin 6) : ¬ (join Z w).Reachable x (w i) := by
  have xa : (join Z w).Adj (w 0) (w 1) := new_edge (by decide)
  have bc : (join Z w).Adj (w 2) (w 3) := new_edge (by decide)
  have dy : (join Z w).Adj (w 4) (w 5) := new_edge (by decide)
  have yx : (join Z w).Adj (w 5) (w 0) := new_edge (by decide)
  intro r
  fin_cases i
  · exact p r.symm
  · exact p (xa.reachable.trans r.symm)
  · exact q r.symm
  · exact q (bc.reachable.trans r.symm)
  · exact p ((yx.symm.reachable.trans dy.symm.reachable).trans r.symm)
  · exact p (yx.symm.reachable.trans r.symm)

omit [Fintype V] in
/-- A component avoiding all positions of the operation is unchanged. -/
theorem unchanged {A B : SimpleGraph V} (h : ∀ i j, (∀ k, i ≠ w k) → A.Adj i j → B.Adj i j)
    (miss : ∀ i, ¬ B.Reachable x (w i)) (path : A.Reachable x y) : B.Reachable x y := by
  rw [reachable_iff_reflTransGen] at path
  induction path with
  | refl => exact .refl _
  | @tail a b _ e ih =>
    exact ih.trans (h a b (fun k t => miss k (t ▸ ih)) e).reachable

omit [Fintype V] in
theorem outside (i j : V) (off : ∀ k, i ≠ w k) : (join Z w).Adj i j ↔ Z.Adj i j := by
  have no (T : SimpleGraph (Fin 6)) : ¬ (T.map w).Adj i j := by
    intro h
    obtain ⟨k,_,_,e,_⟩ := (map_adj _ _ _ _).mp h
    exact off k e.symm
  exact ⟨fun h => h.elim And.left (fun a => (no add a).elim),fun h => .inl ⟨h,no cut⟩⟩

omit [Fintype V] in
theorem untouched (Z : SimpleGraph V) (w : Fin 6 ↪ V) (x : V) :
    (∀ i, ¬ (join Z w).Reachable x (w i)) ↔ ∀ i, ¬ Z.Reachable x (w i) := by
  exact ⟨fun n i p => n i (unchanged (fun u v h => (outside u v h).mpr) n p),
    fun n i p => n i (unchanged (fun u v h => (outside u v h).mp) n p)⟩

theorem spare_eq (off : ∀ i, ¬ Z.Reachable x (w i)) :
    EvenAt (join Z w) x ↔ EvenAt Z x := by
  have eq : (join Z w).Reachable x = Z.Reachable x :=
    funext fun _ => propext ⟨unchanged (fun i j n => (outside i j n).mp)
      off,unchanged (fun i j n => (outside i j n).mpr) ((untouched Z w x).mpr off)⟩
  unfold EvenAt
  simp only [eq]

theorem Opening.criterion [DecidableRel K.Adj] (o : Opening K Z w) (g : Geometry K) :
    Ready K (K \ join Z w) ↔
      (∀ v, (∀ i, ¬ Z.Reachable v (w i)) → EvenAt Z v) ∧
      ((paths Z w).Reachable (w 2) (w 3) → EvenAt (paths Z w) (w 2)) := by
  rw [ready_iff g o.sub o.two (w 0)]
  constructor
  · intro test
    constructor
    · exact fun v off => (spare_eq off).mp
        (test v (fun h => (untouched Z w v).mpr off 0 h.symm))
    intro p
    have r := last_component (spare g o.sub o.two) test (w 2)
    simpa only [EvenAt,o.path_eq p] using r
  rintro ⟨away,even⟩ v far
  by_cases r : (join Z w).Reachable (w 2) v
  · have p := o.middle (fun h => far (h.trans r))
    have eq : (join Z w).Reachable v = (join Z w).Reachable (w 2) :=
      funext fun _ => propext ⟨r.trans,r.symm.trans⟩
    simpa only [EvenAt,eq,o.path_eq p] using even p
  have off := (untouched Z w v).mp (hit far r)
  exact (spare_eq off).mpr (away v off)

theorem Opening.separate (o : Opening K Z w) (split : ¬ Z.Reachable (w 1) (w 4)) :
    ¬ (paths Z w).Reachable (w 2) (w 3) := by
  intro p
  exact split (o.ab.reachable.trans ((p.mono (show paths Z w ≤ Z from fun _ _ e => e.1)).trans
    o.cd.reachable))

theorem Opening.gain [DecidableRel K.Adj] {z : V → F2} {U : Finset V}
    (o : Opening K Z w) (g : Geometry K) (state : Narrow K z U)
    (even : ∀ v, (∀ i, ¬ Z.Reachable v (w i)) → EvenAt Z v)
    (path : (paths Z w).Reachable (w 2) (w 3) → EvenAt (paths Z w) (w 2)) :
    ∃ q, Better K z q := by
  obtain ⟨u,_,v,h⟩ := (o.criterion g).mpr ⟨even,path⟩
  exact gain_of_tait g state (duet_finish g u v h)

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Splice
