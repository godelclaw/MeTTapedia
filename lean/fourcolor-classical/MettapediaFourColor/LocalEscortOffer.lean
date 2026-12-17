import MettapediaFourColor.LocalEscortFlip

/-! # A strict move can always be prepared with at most four new requirements -/
namespace FourColor.Augment.Local.Escort
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} {G M N A B D H : SimpleGraph V} {p q : V → F2} {x y : V}

variable [Fintype V]

theorem weight (A : SimpleGraph V) [Fintype A.edgeSet] : size A = A.edgeFinset.card := by
  unfold size
  congr 2
  exact Subsingleton.elim _ _

theorem divide (A B : SimpleGraph V) : size (A \ B) + size (A ⊓ B) = size A := by
  classical
  rw [weight (A \ B),weight (A ⊓ B),weight A,edgeFinset_sdiff,edgeFinset_inf,
    Finset.card_sdiff_add_card_inter]

theorem mono (h : A ≤ B) : size A ≤ size B :=
  Finset.card_le_card (edgeFinset_mono h)

theorem covered (h : A ≤ B) : size (A \ B) = 0 := by
  classical
  rw [weight (A \ B),edgeFinset_sdiff,Finset.sdiff_eq_empty_iff_subset.mpr (edgeFinset_mono h)]
  rfl

theorem err {Y : Finset (Sym2 V)} (e : Exceptions M Y G p) : size (req G p \ M) ≤ Y.card := by
  rw [weight]
  apply Finset.card_le_card
  rintro ⟨i,j⟩ h
  have a : (req G p \ M).Adj i j := mem_edgeFinset.mp h
  exact (e i j a.1).resolve_left a.2

structure Offer (M N J : SimpleGraph V) (d : ℕ) : Prop where
  near : size (M \ N) ≤ d + 2
  room : size M + d < size N
  limit : size (J \ N) ≤ d
  new : size (J \ M) + 2*d ≤ 2 * size (M \ N)

variable [DecidableRel G.Adj]

theorem turn_offer (g : Geometry G) (a : State G M p) (t : State G N q) (n : Full G N)
    (budget : size M + size (M \ N) = size N)
    (pos : 0 < size (M \ N)) (must : M \ N ≤ req G p) :
    ∃ r d, Good G r ∧ Offer M N (req G r) d := by
  have h : M \ N ≤ G \ N := fun _ _ e => ⟨a.sub e.1,e.2⟩
  have cost : size (N \ M) ≤ 2 * size (M \ N) := by
    have := divide M N
    have b := divide N M
    rw [inf_comm] at b
    omega
  obtain ⟨c,l,f⟩ := cheap h (fun i => (degree_instance_independent i _ _).trans (n.two g i))
    pos cost
  let R := rim c (M \ N)
  have cut : R.card = 2 := (rim_eq c _ (cuts a t must c)).trans l
  have sub : R ⊆ (M \ N).edgeFinset := by
    rintro ⟨i,j⟩ m
    exact mem_edgeFinset.mpr (rim_mem.mp m).1
  let Y := (M \ N).edgeFinset \ R
  have div : Y.card + 2 = size (M \ N) := by
    rw [← cut,weight]
    exact Finset.card_sdiff_add_card_eq_card sub
  obtain ⟨r,k⟩ := settle g (flip c p)
  obtain ⟨E,o,e⟩ := cool_hold g n.toPairingChange (reverse_wrong a t must) k
  obtain ⟨F,u,v⟩ := cool_hold g (show PairingChange G M from ⟨a.sub,a.unique⟩)
    (reverse_old a) k
  have paid : size (req G r.val \ M) ≤ 4 := (err v).trans (u.trans ((rim_le _ _).trans f))
  exact ⟨r.val,Y.card,r.property,div.ge,by omega,(err e).trans o,by omega⟩

theorem prepare (g : Geometry G) (a : State G M p) (t : State G N q) (n : Full G N)
    (budget : size M + size (M \ N) ≤ size N) (open' : size M < size N) :
    ∃ r d, Good G r ∧ Offer M N (req G r) d := by
  have price := covered (forced a)
  have sub : req G p \ N ≤ M \ N := fun _ _ e => ⟨forced a e.1,e.2⟩
  rcases budget.lt_or_eq with l|eq
  · exact ⟨p,size (M \ N),good a,by omega,l,mono sub,by omega⟩
  by_cases must : M \ N ≤ req G p
  · exact turn_offer g a t n eq (by omega) must
  have strict : req G p \ N < M \ N := lt_of_le_not_ge sub
    (fun e => must fun _ _ h => (e h).1)
  have narrow : size (req G p \ N) < size (M \ N) :=
    by rw [weight,weight]; exact Finset.card_lt_card (edgeFinset_strict_mono strict)
  exact ⟨p,size (M \ N)-1,good a,by omega,by omega,by omega,by omega⟩

end
end FourColor.Augment.Local.Escort
