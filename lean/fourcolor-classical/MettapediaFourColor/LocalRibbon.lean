import MettapediaFourColor.LocalPuncture

/-!
# An embedded region with two exposed outlets

Only the two specified vertices may receive an alternating edge
leaving the region. All other crossing edges are compulsory. Old
compulsory partners at either inner tip must lie outside. These are
tests of the old field. They do not refer to a target matching.
-/
namespace FourColor.Augment.Local
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] {G : SimpleGraph V} {p : V → F2}
  {D : Finset V} {S : V → Prop} {x y : V}

structure Ribbon (G : SimpleGraph V) (p : V → F2) (S : V → Prop) (x y : V) : Prop where
  fork : Fork G S
  first : ¬ S x
  last : ¬ S y
  outlet : ∀ i j, S i → ¬ S j → G.Adj i j → p i ≠ p j → j = x ∨ j = y
  separate : ∀ i j k, S i → S j → (k = x ∨ k = y) → G.Adj i k → G.Adj j k → i = j
  clear : ∀ i j k, S i → S j → (k = x ∨ k = y) → G.Adj i k → G.Adj i j → p i ≠ p j

def reverseSide (p : V → F2) (S : V → Prop) (i : V) : F2 := if S i then p i + 1 else p i

omit [Fintype V] in
theorem inside_iff {i : V} : p i ≠ reverseSide p S i ↔ S i := by
  by_cases h : S i <;> simp [reverseSide,h]

omit [Fintype V] in
theorem Ribbon.along (w : Ribbon G p S x y) {i j : V} (a : S i) (b : ¬ S j)
    (e : (req G (reverseSide p S)).Adj i j) : j = x ∨ j = y := by
  apply w.outlet _ _ a b e.1
  have t := e.2
  simp [reverseSide,a,b] at t
  intro r
  simp [r] at t

omit [Fintype V] in
theorem Ribbon.support (w : Ribbon G p S x y) :
    Supported G p (reverseSide p S) {x,y} := by
  intro i j e n
  have t := e.2
  by_cases a : S i <;> by_cases b : S j
  · exact (n ⟨e.1,by simpa [reverseSide,a,b] using t⟩).elim
  · exact .inr (by simpa using w.along a b e)
  · exact .inl (by simpa using w.along b a e.symm)
  exact (n ⟨e.1,by simpa [reverseSide,a,b] using t⟩).elim

theorem Ribbon.good (w : Ribbon G p S x y) (c : Core G p D)
    (a : x ∈ D) (b : y ∈ D) (d : p x ≠ p y) : Good G (reverseSide p S) := by
  have old {i j : V} (u : S i ↔ S j) (e : (req G (reverseSide p S)).Adj i j) :
      (req G p).Adj i j := by
    refine ⟨e.1,?_⟩
    by_cases h : S i
    · simpa [reverseSide,h,u.mp h] using e.2
    simpa [reverseSide,h,mt u.mpr h] using e.2
  have free {i} (m : i = x ∨ i = y) : Free (req G p) i :=
    avail.mp (c.inside (m.elim (fun h => h.symm ▸ a) (fun h => h.symm ▸ b)))
  have tips {j k} (u : j = x ∨ j = y) (v : k = x ∨ k = y) (e : p j = p k) : j = k := by
    grind
  refine ⟨fun _ _ h => h.1,?_⟩
  intro i j k l r
  by_cases hi : S i <;> by_cases hj : S j <;> by_cases hk : S k
  · exact c.good.unique (old (iff_of_true hi hj) l) (old (iff_of_true hi hk) r)
  · exact (w.clear _ _ _ hi hj (w.along hi hk r) r.1 l.1 (old (iff_of_true hi hj) l).2).elim
  · exact (w.clear _ _ _ hi hk (w.along hi hj l) l.1 r.1 (old (iff_of_true hi hk) r).2).elim
  · exact tips (w.along hi hj l) (w.along hi hk r) (by
      simpa [reverseSide,hj,hk] using l.2.symm.trans r.2)
  · exact w.separate _ _ _ hj hk (w.along hj hi l.symm) l.1.symm r.1.symm
  · exact (free (w.along hj hi l.symm) _ (old (iff_of_false hi hk) r)).elim
  · exact (free (w.along hk hi r.symm) _ (old (iff_of_false hi hj) l)).elim
  exact c.good.unique (old (iff_of_false hi hj) l) (old (iff_of_false hi hk) r)

variable [DecidableRel G.Adj]

theorem Ribbon.other (w : Ribbon G p S x y) (g : Geometry G) : Fork G (fun i => ¬ S i) := by
  obtain ⟨i,j,k,ij,ik,jk,t⟩ := Finset.card_eq_three.mp
    ((G.card_neighborFinset_eq_degree x).trans
      ((degree_instance_independent x _ _).trans (g.incidentDegree x)))
  have a : G.Adj x i := by rw [← mem_neighborFinset,t]; simp
  have b : G.Adj x j := by rw [← mem_neighborFinset,t]; simp
  have r : G.Adj x k := by rw [← mem_neighborFinset,t]; simp
  have cap {i j} (u : G.Adj x i) (v : G.Adj x j) (d : i ≠ j) (s : S i) : ¬ S j :=
    fun m => d (w.separate i j _ s m (.inl rfl) u.symm v.symm)
  by_cases u : S i
  · exact ⟨x,j,k,w.first,cap a b ij u,cap a r ik u,b,r,jk⟩
  by_cases v : S j
  · exact ⟨x,i,k,w.first,u,cap b r jk v,a,r,ik⟩
  exact ⟨x,i,j,w.first,u,v,a,b,ij⟩

theorem Ribbon.progress (w : Ribbon G p S x y)
    (g : Geometry G) (five : CyclicallyFiveEdgeConnected G)
    (c : Core G p D) (a : x ∈ D) (b : y ∈ D) (d : p x ≠ p y) :
    Better G p (reverseSide p S) := by
  apply w.support.fork c.good (w.good c a b d) (c.across a b d) g five
    ((Finset.card_insert_le _ _).trans (by simp))
  · simpa only [Fork,inside_iff] using w.fork
  simpa only [Fork,inside_iff] using w.other g

end
end FourColor.Augment.Local
