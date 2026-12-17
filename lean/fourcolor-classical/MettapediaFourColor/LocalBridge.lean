import MettapediaFourColor.LocalCooling

/-! # A common matching bounds the simultaneous changes at a saddle -/

namespace FourColor.Augment.Local
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
attribute [local instance] Classical.propDecidable

variable {V : Type} {G P : SimpleGraph V} {p q : V → F2}

theorem close_fields {E F : Finset (Sym2 V)} (m : PairingChange G P)
    (a : Exceptions P E G p) (b : Exceptions P F G q) :
    Fits (Width (3*(E.card + F.card))) (Clash (req G p) (req G q)) := by
  classical
  have pick (x : V) : ∃ t, ∀ y, P.Adj x y → y = t := by
    by_cases h : Free P x
    · exact ⟨x,fun y k => (h y k).elim⟩
    obtain ⟨t,e⟩ := not_forall_not.mp h
    exact ⟨t,fun _ k => m.unique k e⟩
  choose t ht using pick
  let U := E ∪ F
  let D := U.biUnion Sym2.toFinset
  let C := U ∪ D.image (fun i => s(i,t i))
  refine ⟨C,?_,?_⟩
  · have d : D.card ≤ U.card * 2 := by
      refine Finset.card_biUnion_le.trans ?_
      simpa using Finset.sum_le_sum (s := U)
        (f := fun z => z.toFinset.card) (g := fun _ => 2)
        (fun i _ => by rw [Sym2.card_toFinset]; split <;> decide)
    have h := (Finset.card_union_le U (D.image (fun i => s(i,t i)))).trans
      (Nat.add_le_add_left (Finset.card_image_le) _)
    change C.card ≤ _
    have c : C.card ≤ U.card + D.card := h
    have e : U.card ≤ E.card + F.card := Finset.card_union_le _ _
    omega
  have touching {x y z : V} (h : P.Adj x y) (k : s(x,z) ∈ U) :
      s(x,y) ∈ C := by
    refine Finset.mem_union.mpr (.inr (Finset.mem_image.mpr ⟨x,?_,?_⟩))
    · exact Finset.mem_biUnion.mpr ⟨_,k,Sym2.mem_toFinset.mpr (Sym2.mem_mk_left _ _)⟩
    · rw [ht x y h]
  have protect {r : V → F2} {x y : V} (ex : Exceptions P U G r)
      (h : P.Adj x y) (k : Reject (req G r) x y) : s(x,y) ∈ C := by
    rcases k with ⟨z,l,n⟩|⟨z,l,n⟩
    · exact touching h ((ex _ _ l).resolve_left fun e => n (m.unique e h))
    · rw [Sym2.eq_swap]
      exact touching h.symm ((ex _ _ l).resolve_left fun e => n (m.unique e h.symm))
  have a' : Exceptions P U G p :=
    fun i j l => (a i j l).imp_right fun z => Finset.mem_union.mpr (.inl z)
  have b' : Exceptions P U G q :=
    fun i j l => (b i j l).imp_right fun z => Finset.mem_union.mpr (.inr z)
  rintro i j (⟨e,k⟩|⟨e,k⟩)
  · exact (a' i j e).elim (fun h => protect b' h k) (fun u => Finset.mem_union.mpr (.inl u))
  · exact (b' i j e).elim (fun h => protect a' h k) (fun u => Finset.mem_union.mpr (.inl u))

theorem bridge [Fintype V] [DecidableRel G.Adj] (g : Geometry G)
    {E : Finset (Sym2 V)} {k : ℕ} (size : 6 * E.card ≤ k)
    (m : PairingChange G P) (a : Exceptions P E G p)
    {u v : Field G} (l : Cool G p u.val) (r : Cool G p v.val) :
    Route (Width k) u v := by
  obtain ⟨A,i,h⟩ := cool_hold g m a l
  obtain ⟨B,j,t⟩ := cool_hold g m a r
  obtain ⟨C,c,d⟩ := close_fields m h t
  change C.card ≤ _ at c
  exact .single ⟨C,show C.card ≤ k by omega,d⟩

end
end FourColor.Augment.Local
