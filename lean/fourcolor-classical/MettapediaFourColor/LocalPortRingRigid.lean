import MettapediaFourColor.LocalPortRingParity

/-!
# Where a list failure must live

If an edge has unequal lists, name its first endpoint with a
colour the other cannot use. In a critical set this could only
harm the remaining neighbour. Handshaking rules out a critical
subset with a single vertex of degree one.
-/
namespace FourColor.Augment.Local.Port.Ring
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
local instance (V : Type) : DecidableEq V := Classical.typeDecidableEq V

variable {V : Type} {G : SimpleGraph V} {S T : Finset V} {L : V → Finset Ink} {x y : V}

theorem Critical.covers (bad : Critical G T L) (thin : Thin G S)
    (plenty : Plenty L S) (sub : T ⊆ S) (hv : x ∈ T) :
    near G T x = near G S x :=
  Finset.eq_of_subset_of_card_le (near_mono sub x)
    ((thin x (sub hv)).trans ((plenty x (sub hv)).trans (bad.tight hv)))

theorem Critical.agree (bad : Critical G S L) (thin : Thin G S) (plenty : Plenty L S)
    (hx : x ∈ S) (hy : y ∈ S) (e : G.Adj x y) : L x ⊆ L y := by
  intro c hc
  by_contra off
  obtain ⟨T,ts,f⟩ := critical (fun h => bad.bad (fixed (G := G) hc h))
  have sub : T ⊆ S := ts.trans (Finset.erase_subset _ _)
  have diff : x ∉ T := fun h => Finset.notMem_erase x S (ts h)
  let hit (v : T) := G.Adj x v.val ∧ c ∈ L v.val
  have once (v w : T) (hv : hit v) (hw : hit w) : v = w := by
    have vy : v.val ≠ y := fun eq => off (eq ▸ hv.2)
    have wy : w.val ≠ y := fun eq => off (eq ▸ hw.2)
    by_contra ne
    have vw : v.val ≠ w.val := fun eq => ne (Subtype.ext eq)
    have inc : ({v.val,w.val,y} : Finset V) ⊆ near G S x := by
      simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff,mem_near]
      exact ⟨⟨sub v.property,hv.1⟩,⟨sub w.property,hw.1⟩,hy,e⟩
    have := (Finset.card_le_card inc).trans (thin x hx)
    simp [vy,wy,vw] at this
  have keep (v : T) (m : ¬hit v) : fix G L x c v.val = L v.val := by
    unfold fix
    split
    · exact Finset.erase_eq_of_notMem (fun a => m ⟨‹_›,a⟩)
    rfl
  have enough (v : T) (m : ¬hit v) : 2 ≤ (near G T v.val).card := by
    have k := f.tight v.property
    rw [keep v m] at k
    exact (plenty _ (sub v.property)).trans k
  have one (v) (mv : v ∈ T) : 1 ≤ (near G T v).card := by
    refine le_trans ?_ (f.tight mv)
    have lo := plenty _ (sub mv)
    unfold fix
    by_cases h : c ∈ L v
    · split
      · rw [Finset.card_erase_of_mem h]
        omega
      omega
    rw [Finset.erase_eq_of_notMem h,ite_self]
    omega
  have clear (v) (mv : v ∈ T) : fix G L x c v = L v := by
    apply keep ⟨v,mv⟩
    intro adverse
    have two := even_drop (thin.smaller sub) hit once enough one mv
    have eq := Finset.eq_of_subset_of_card_le (near_mono sub v)
      ((thin _ (sub mv)).trans two.ge)
    have vx : x ∈ near G S v := mem_near.mpr ⟨hx,adverse.1.symm⟩
    exact diff (mem_near.mp (eq.symm ▸ vx : x ∈ near G T v)).1
  obtain ⟨p,m,k⟩ := bad.small _ sub (fun eq => diff (eq.symm ▸ hx))
  exact f.bad ⟨p,fun v mv => by rw [clear v mv]; exact m v mv,k⟩

/-- Only edges on which the lists agree need an auxiliary colouring. -/
theorem fill (thin : Thin G S) (plenty : Plenty L S) (q : V → Ink)
    (mem : ∀ v ∈ S, q v ∈ L v)
    (alt : ∀ ⦃v w⦄, v ∈ S → w ∈ S → G.Adj v w → L v = L w → q v ≠ q w) :
    Allows G S L := by
  by_contra fail
  obtain ⟨T,sub,bad⟩ := critical fail
  have small : Plenty L T := fun _ h => plenty _ (sub h)
  refine bad.bad ⟨q,fun _ m => mem _ (sub m),?_⟩
  intro v w mv mw e
  exact alt (sub mv) (sub mw) e (Finset.Subset.antisymm
    (bad.agree (thin.smaller sub) small mv mw e)
    (bad.agree (thin.smaller sub) small mw mv e.symm))

end
end FourColor.Augment.Local.Port.Ring
