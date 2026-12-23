import Mettapedia.Combinatorics.WitnessRigidity.ForestTransportOwner

/-!
# A covering that splits each uniquely represented edge increases local girth
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.ForestTransport
open Finset JointTest TreeTransport UniformTransport
open scoped Classical


variable {E V F W : Type*}
variable {a b : E → V} {u v : F → W} {m : ℕ}

theorem extend (p : F → E)
    (lift : ∀ s, Forest a b (s.image p) → Forest u v s)
    (split : ∀ e : F, ∃ c : W → Bool, c (u e) ≠ c (v e) ∧
      ∀ d, p d ≠ p e → c (u d) = c (v d))
    (hf : LocalForest a b m) : LocalForest u v (m+1) := by
  intro s hs
  by_cases hk : (s.image p).card ≤ m
  · exact lift s (hf _ hk)
  have he := card_image_le (s := s) (f := p)
  have hi : Set.InjOn p s := card_image_iff.mp (by omega)
  obtain ⟨e,he'⟩ := card_pos.mp (show 0 < s.card by omega)
  obtain ⟨c,hc,hd⟩ := split e
  apply cut c e hc (fun d hd' hn => hd d (fun h => hn (hi hd' he' h)))
  intro t ht hn
  have hh : t ⊂ s := ⟨ht,fun h => hn (h he')⟩
  have hlt := card_lt_card hh
  exact lift t (hf _ (card_image_le.trans (by omega)))

def Incident (a b : E → V) (x : V) (e : E) := x = a e ∨ x = b e

theorem cover (p : F → E) (q : W → V)
    (ha : ∀ e, q (u e) = a (p e)) (hb : ∀ e, q (v e) = b (p e))
    (hi : ∀ w x y, Incident u v w x → Incident u v w y → p x = p y → x = y)
    (s : Finset F) (h : Forest a b (s.image p)) : Forest u v s := by
  intro r
  obtain ⟨f,hf,hr,hf'⟩ := h (q r)
  let g (e : F) := if f (p e) = a (p e) then u e else v e
  have hg (e : F) : Incident u v (g e) e := by unfold Incident g; split <;> simp
  have map (e : F) (he : e ∈ s) : q (g e) = f (p e) := by
    unfold g
    split
    · exact (ha e).trans (by symm; assumption)
    · exact (hb e).trans ((hf _ (mem_image_of_mem p he)).resolve_left (by assumption)).symm
  refine ⟨g,fun e _ => hg e,fun e he h => hr _ (mem_image_of_mem _ he)
    ((map _ he).symm.trans (congrArg q h)),?_⟩
  intro x hx y hy hxy
  apply hi (g x) _ _ (hg _) (by rw [hxy]; exact hg _)
  exact hf' (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
    ((map _ hx).symm.trans ((congrArg q hxy).trans (map _ hy)))

end Mettapedia.Combinatorics.WitnessRigidity.ForestTransport
