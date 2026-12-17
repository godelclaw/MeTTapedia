import MettapediaFourColor.LayerRoutes
import Mettapedia.GraphTheory.FourColor.GoertzelV24ResidualTwoFactor

/-!
# Partial matchings with a bipartite remainder

The matched edges need no sign condition. A maximum cut supplies a first
state on every subcubic graph. The rank counts actual unmatched vertices.
A terminal state feeds the residual two-factor theorem.
-/
namespace FourColor.Augment

open SimpleGraph Mettapedia.GraphTheory.FourColor MatchingParity
open GoertzelV24ResidualTwoFactor

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V : Type} {G M : SimpleGraph V}

def Free (M : SimpleGraph V) (x : V) := ∀ y, ¬M.Adj x y

structure State (G M : SimpleGraph V) (q : V → F2) : Prop where
  sub : M ≤ G
  unique : ∀ ⦃x y z⦄, M.Adj x y → M.Adj x z → y = z
  signs : ∀ ⦃x y⦄, G.Adj x y → ¬M.Adj x y → q x ≠ q y

variable [Fintype V]

def rank (M : SimpleGraph V) := (Finset.univ.filter (Free M)).card

theorem descent {N : SimpleGraph V} (keep : ∀ x, Free N x → Free M x)
    (gain : ∃ x, Free M x ∧ ¬Free N x) : rank N < rank M := by
  apply Finset.card_lt_card
  simp only [Finset.ssubset_def, Finset.subset_iff, Finset.mem_filter,
    Finset.mem_univ, true_and]
  exact ⟨keep, fun h => gain.elim fun x hx => hx.2 (h hx.1)⟩

private def cost (G : SimpleGraph V) (q : V → F2) (u v : V) : ℤ :=
  if G.Adj u v ∧ q u = q v then 1 else 0

def score (G : SimpleGraph V) (q : V → F2) := ∑ u, ∑ v, cost G q u v

private theorem update (x : V) (p q : V → F2)
    (same : ∀ t, t ≠ x → p t = q t) :
    score G p - score G q =
      2 * ∑ v, (cost G p x v - cost G q x v) := by
  let d := fun u v => cost G p u v - cost G q u v
  have split (u v : V) :
      cost G p u v - cost G q u v =
        (if u = x then d x v else 0) + (if v = x then d x u else 0) := by
    by_cases h : u = x
    · subst u
      by_cases k : v = x
      · subst v
        simp [cost,d]
      simp [k,d]
    by_cases k : v = x
    · subst v
      simp [h,d,cost,adj_comm (u := u) (v := x),eq_comm (a := p u),eq_comm (a := q u)]
    simp [h,k,cost,same u h,same v k]
  unfold score
  rw [← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib,split,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun u v => if u = x then d x v else 0)]
  simp [d,two_mul,show cost G p x x = 0 by simp [cost],show cost G q x x = 0 by simp [cost]]

theorem start (G : SimpleGraph V)
    (bound : ∀ v, G.degree v ≤ 3) :
    ∃ p, State G (Layer.horizontal G p) p ∧ ∀ q, score G p ≤ score G q := by
  classical
  obtain ⟨p,_,best⟩ := Finset.exists_min_image Finset.univ (score G) Finset.univ_nonempty
  refine ⟨p,⟨fun _ _ h => h.1, ?_, fun _ _ e h k => h ⟨e,k⟩⟩,fun q => best q (Finset.mem_univ _)⟩
  intro x y z hy hz
  by_contra ne
  let q := fun v => if v = x then p v + 1 else p v
  have opt := best q (Finset.mem_univ _)
  have change := update (G := G) x p q (fun t h => by simp [q,h])
  have count : ∑ v, cost G p x v + ∑ v, cost G q x v = (G.degree x : ℤ) := by
    rw [← Finset.sum_add_distrib]
    have eq (v : V) : cost G p x v + cost G q x v = if G.Adj x v then 1 else 0 := by
      by_cases e : G.Adj x v
      · have bits : ∀ a b : F2, (if a = b then (1:ℤ) else 0) +
            (if a + 1 = b then 1 else 0) = 1 := by decide +kernel
        simpa [cost,e,q,e.ne.symm] using bits (p x) (p v)
      simp [cost,e]
    simp_rw [eq]
    rw [← Finset.sum_filter, ← G.card_neighborFinset_eq_degree]
    have f : Finset.univ.filter (G.Adj x) = G.neighborFinset x := by ext; simp
    rw [f]
    simp
  have subset : ({y,z} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
  have low := Finset.sum_le_sum_of_subset_of_nonneg (f := cost G p x) subset
    (by intro i _ _; unfold cost; split <;> omega)
  rw [Finset.sum_pair ne, show cost G p x y = 1 by simp [cost,hy.1,show p y = p x from hy.2.symm],
    show cost G p x z = 1 by simp [cost,hz.1,show p z = p x from hz.2.symm]] at low
  rw [Finset.sum_sub_distrib] at change
  have b := bound x
  omega

theorem terminal [DecidableEq V] [DecidableRel G.Adj] {q : V → F2}
    (cubic : HasCubicIncidentEdgeTriples G) (s : State G M q)
    (done : ∀ v, ¬ Free M v) : TaitColorable G := by
  have hit : ∀ v, ∃ w, M.Adj v w := fun v => Classical.byContradiction
    fun h => done v fun w e => h ⟨w,e⟩
  choose t ht using hit
  let pair : Pairing V := ⟨t, fun v => s.unique (ht _) (ht v).symm, fun v => (ht v).ne.symm⟩
  apply taitColorable_of_residualGraph_isBipartite cubic pair (fun v => s.sub (ht v))
  let e : F2 ≃ Fin 2 := Fintype.equivOfCardEq (by decide +kernel)
  exact ⟨Coloring.mk (fun v => e (q v)) fun {x y} h eq =>
    s.signs h.1 (fun m => h.2 (s.unique (ht x) m)) (e.injective eq)⟩

end
end FourColor.Augment
