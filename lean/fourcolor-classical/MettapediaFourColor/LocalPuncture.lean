import MettapediaFourColor.LocalFork

/-!
# Connectivity after deleting exposed sites

Choose a component in the alternating graph away from the deleted
sites, reverse its phase, and minimize the number of compulsory pairs
only at the deleted sites. Neighbours of a deleted site must be loose
and incident to at most one deleted site. Every remaining vertex then
has two neighbours in its own component.
-/
namespace FourColor.Augment.Local
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] {G : SimpleGraph V} {p q : V → F2}
  {X : Finset V}

def away (G : SimpleGraph V) (p : V → F2) (X : Finset V) :=
  (G \ req G p).induce {x | x ∉ X}

def ClearPorts (G : SimpleGraph V) (p : V → F2) (X : Finset V) :=
  ∀ i, i ∉ X → ∀ j ∈ X, G.Adj i j →
    Free (req G p) i ∧ ∀ k ∈ X, G.Adj i k → k = j

variable [DecidableRel G.Adj]

theorem outside_fork (g : Geometry G) (s : Good G p) (h : ClearPorts G p X)
    (x : {i // i ∉ X}) :
    ∃ y z, (away G p X).Adj x y ∧ (away G p X).Adj x z ∧ y ≠ z := by
  classical
  let B (i : V) := i ∈ X ∨ (req G p).Adj x i
  have uniq {i j} (a : G.Adj x i) (b : G.Adj x j) (u : B i) (v : B j) : i = j := by
    rcases u with u|u <;> rcases v with v|v
    · exact (h _ x.2 _ v b).2 _ u a
    · exact ((h _ x.2 _ u a).1 _ v).elim
    · exact ((h _ x.2 _ v b).1 _ u).elim
    exact s.unique u v
  obtain ⟨i,j,k,ij,ik,jk,t⟩ := Finset.card_eq_three.mp
    ((G.card_neighborFinset_eq_degree x).trans
      ((degree_instance_independent (x : V) _ _).trans (g.incidentDegree x)))
  have a : G.Adj x i := by rw [← mem_neighborFinset,t]; simp
  have b : G.Adj x j := by rw [← mem_neighborFinset,t]; simp
  have c : G.Adj x k := by rw [← mem_neighborFinset,t]; simp
  have pair {y z} (l : G.Adj x y) (r : G.Adj x z) (n : y ≠ z) (v : ¬B y) (w : ¬B z) :
      ∃ y z, (away G p X).Adj x y ∧ (away G p X).Adj x z ∧ y ≠ z :=
    ⟨⟨y,fun e => v (.inl e)⟩,⟨z,fun e => w (.inl e)⟩,
      ⟨l,fun e => v (.inr e)⟩,⟨r,fun e => w (.inr e)⟩,fun e => n (congrArg Subtype.val e)⟩
  by_cases u : B i
  · exact pair b c jk (fun v => ij (uniq a b u v)) (fun v => ik (uniq a c u v))
  by_cases v : B j
  · exact pair a c ik u (fun w => jk (uniq b c v w))
  exact pair a b ij u v

theorem adjust (g : Geometry G) (r : V → F2) (X : Finset V) :
    ∃ q, (∀ i ∉ X, q i = r i) ∧ ∀ i ∈ X, ¬ Hot G q i := by
  let A := Finset.univ.filter fun q : V → F2 => ∀ i ∉ X, q i = r i
  obtain ⟨q,h,d⟩ := A.exists_min_image (fun q => (edges G q).card)
    ⟨r,Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun _ _ => rfl⟩⟩
  have fixed := (Finset.mem_filter.mp h).2
  refine ⟨q,fixed,fun i hi t => ?_⟩
  exact (drop g t).not_ge (d _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    fun j n => (turn_off q (show j ≠ i from fun e => n (e.symm ▸ hi))).trans (fixed j n)⟩))

omit [Fintype V] [DecidableRel G.Adj] in
theorem Supported.stable_outside (s : Good G p) (h : ClearPorts G p X)
    (l : Supported G p q X) (k : ∀ i ∈ X, ¬ Hot G q i) : Good G q := by
  refine stable.mpr fun i hot => ?_
  by_cases a : i ∈ X
  · exact k _ a hot
  obtain ⟨j,r,b,c,d⟩ := hot
  have force {v} (e : (req G q).Adj i v) : v ∈ X ∨ (req G p).Adj i v :=
    or_iff_not_imp_right.mpr fun t => (l _ _ e t).resolve_left a
  apply d
  rcases force b with u|u <;> rcases force c with v|v
  · exact (h _ a _ v c.1).2 _ u b.1
  · exact ((h _ a _ u b.1).1 _ v).elim
  · exact ((h _ a _ v c.1).1 _ u).elim
  exact s.unique u v

theorem puncture (g : Geometry G) (five : CyclicallyFiveEdgeConnected G)
    (s : Good G p) (h : ClearPorts G p X) (e : Together G p X) (bound : X.card ≤ 2)
    (x y : {i // i ∉ X}) (far : ¬(away G p X).Reachable x y) :
    ∃ q, Better G p q := by
  let H := away G p X
  let r (i : V) : F2 := if hi : i ∉ X then
    if H.Reachable x ⟨i,hi⟩ then p i + 1 else p i
    else p i
  obtain ⟨q,f,k⟩ := adjust g r X
  have phase (i : {i // i ∉ X}) : q i = if H.Reachable x i then p i + 1 else p i := by
    rw [f _ i.2]; simp [r,i.2]
  have support : Supported G p q X := by
    intro i j a b
    by_contra! no
    let u : {i // i ∉ X} := ⟨i,no.1⟩
    let v : {i // i ∉ X} := ⟨j,no.2⟩
    have d : H.Adj u v := ⟨a.1,b⟩
    have eq : H.Reachable x u ↔ H.Reachable x v :=
      ⟨fun z => z.trans d.reachable,fun z => z.trans d.symm.reachable⟩
    have l : q u = q v := a.2
    simp only [phase u,phase v,eq] at l
    apply b
    refine ⟨a.1,?_⟩
    change p u = p v
    split at l <;> simpa using l
  have differ (i : {i // i ∉ X}) : p i ≠ q i ↔ H.Reachable x i := by
    rw [phase]; split <;> rename_i z <;> simp [z]
  refine ⟨q,support.fork s (support.stable_outside s h k) e g five bound ?_ ?_⟩
  · obtain ⟨i,j,a,b,n⟩ := outside_fork g s h x
    exact ⟨x,i,j,(differ x).mpr .rfl,(differ i).mpr a.reachable,
      (differ j).mpr b.reachable,a.1,b.1,fun t => n (Subtype.ext t)⟩
  obtain ⟨i,j,a,b,n⟩ := outside_fork g s h y
  exact ⟨y,i,j,fun t => far ((differ y).mp t),
    fun t => far (((differ i).mp t).trans a.symm.reachable),
    fun t => far (((differ j).mp t).trans b.symm.reachable),
    a.1,b.1,fun t => n (Subtype.ext t)⟩

theorem Least.robust (l : Least G p)
    (g : Geometry G) (five : CyclicallyFiveEdgeConnected G)
    (h : ClearPorts G p X) (e : Together G p X) (bound : X.card ≤ 2) :
    (away G p X).Preconnected := by
  intro x y
  by_contra far
  obtain ⟨q,a,b⟩ := puncture g five l.good h e bound x y far
  obtain ⟨price,tie⟩ := l.block a
  exact b.elim price.not_gt fun r => (tie r.1.symm).not_gt r.2

theorem Least.alternating (l : Least G p)
    (g : Geometry G) (five : CyclicallyFiveEdgeConnected G) :
    (G \ req G p).Connected := by
  have h : ClearPorts G p ∅ := by simp [ClearPorts]
  have e : Together G p ∅ := ⟨_,best_legal l.good,rfl,by simp⟩
  have a := l.robust g five h e (by simp)
  refine {preconnected := ?_, nonempty := g.conn.nonempty}
  intro x y
  exact (a ⟨x,by simp⟩ ⟨y,by simp⟩).map
    (SimpleGraph.Embedding.induce (G := G \ req G p) {i | i ∉ (∅ : Finset V)}).toHom

theorem Least.pair {D : Finset V} (l : Least G p)
    (g : Geometry G) (five : CyclicallyFiveEdgeConnected G)
    (c : Core G p D) {x y : V} (u : x ∈ D) (v : y ∈ D) (b : p x ≠ p y)
    (openX : ∀ i, G.Adj x i → i ∈ loose G p)
    (openY : ∀ i, G.Adj y i → i ∈ loose G p) :
    (away G p {x,y}).Preconnected := by
  apply l.robust g five _ (c.across u v b) ((Finset.card_insert_le _ _).trans (by simp))
  intro i _ j m a
  have one (k) (z : k ∈ ({x,y} : Finset V)) (r : G.Adj i k) :
      Free (req G p) i ∧ p i ≠ p k := by
    have d : i ∈ loose G p := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at z
      rcases z with rfl|rfl
      · exact openX _ r.symm
      exact openY _ r.symm
    exact ⟨avail.mp d,fun t => avail.mp d _ ⟨r,t⟩⟩
  refine ⟨(one j m a).1,fun k n z => ?_⟩
  have eq := (show ∀ a b c : F2, a ≠ b → a ≠ c → b = c by decide +kernel)
    _ _ _ (one j m a).2 (one k n z).2
  simp only [Finset.mem_insert,Finset.mem_singleton] at m n
  rcases m with a|a <;> rcases n with d|d <;> grind

end
end FourColor.Augment.Local
